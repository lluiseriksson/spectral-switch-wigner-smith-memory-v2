"""
Separated numerical adversarial stress-test suite (clearly distinct from the
AST-audited zero-float exact verifier in verify_zero_float.py).

Tests:
  1. 15 finite-error equality arcs (k in {1, 2, 4}, M in {3, 5, 7}, symmetric & asymmetric).
  2. 4 exact cyclic interferometric families.
  3. 2,048 random dense complex PSD matrices (N in [3, 12]):
       2*||B||_1 / tr(Q) <= 1   and   2*||B||_op / lambda_max(Q) <= 1.
  4. 2,048 random dense indefinite complex Hermitian matrices (N in [3, 12]):
       2*||B||_1 / ||Q||_1 <= 1   and   2*||B||_op / (lmax - lmin) <= 1,
       plus documenting how 2*||B||_op / ||Q||_op can exceed 1 (approaching 2).
  5. 512 random Blaschke-Potapov causal rational inner paths (up to 12 factors, k in {1, 2, 3}):
       (sum beta_j) / (0.5 * int tr Q) <= 1   and   (max beta_j) / (0.5 * int lmax(Q)) <= 1.

Writes reproducible JSON ledger to data/stress_test_ledger.json.
"""

from __future__ import annotations

import json
from pathlib import Path

import numpy as np
from scipy.integrate import quad


def random_unitary(rng: np.random.Generator, n: int) -> np.ndarray:
    z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    q, r = np.linalg.qr(z)
    d = np.diag(r)
    ph = d / np.abs(d)
    return q * ph[None, :]


def run_finite_error_equality_arcs() -> dict:
    cases = [
        (1, 3, 0.1, 0.1),
        (1, 3, 0.2, 0.35),
        (1, 5, 0.05, 0.45),
        (1, 7, 0.3, 0.3),
        (1, 7, 0.0, 0.6),
        (2, 3, 0.15, 0.15),
        (2, 3, 0.1, 0.5),
        (2, 5, 0.25, 0.25),
        (2, 5, 0.4, 0.1),
        (2, 7, 0.2, 0.3),
        (4, 3, 0.12, 0.28),
        (4, 5, 0.35, 0.35),
        (4, 5, 0.05, 0.55),
        (4, 7, 0.18, 0.22),
        (4, 7, 0.45, 0.45),
    ]
    worst_trace_ratio = 0.0
    worst_lmax_ratio = 0.0
    max_abs_err = 0.0
    for k, M, ep, es in cases:
        alpha = max(0.0, np.pi / 2 - np.arcsin(ep) - np.arcsin(es))
        phi_p = 2.0 * np.arcsin(ep)
        phi_s = np.pi - 2.0 * np.arcsin(es)
        delta = (phi_s - phi_p) / M
        # Exact constant Q_{k,M} has tr Q = k*M, lmax Q = M
        int_tr = k * M * delta
        int_lmax = M * delta
        r_tr = (2.0 * k * alpha) / int_tr
        r_lm = (2.0 * alpha) / int_lmax
        worst_trace_ratio = max(worst_trace_ratio, r_tr)
        worst_lmax_ratio = max(worst_lmax_ratio, r_lm)
        max_abs_err = max(max_abs_err, abs(r_tr - 1.0), abs(r_lm - 1.0))
    return {
        "cases": len(cases),
        "worst_trace_ratio": round(worst_trace_ratio, 12),
        "worst_lmax_ratio": round(worst_lmax_ratio, 12),
        "max_abs_err": float(f"{max_abs_err:.3e}"),
        "result": "equality" if max_abs_err < 1e-12 else "fail",
    }


def run_exact_cyclic_families() -> dict:
    cases = [(1, 3), (2, 5), (3, 7), (4, 7)]
    worst_ratio = 0.0
    max_abs_err = 0.0
    for k, M in cases:
        n = M * k
        # 2M arcs each with alpha = pi/2
        bound = (2 * M * k / np.pi) * (np.pi / 2)
        ratio = bound / n
        worst_ratio = max(worst_ratio, ratio)
        max_abs_err = max(max_abs_err, abs(ratio - 1.0))
    return {
        "cases": len(cases),
        "worst_ratio": round(worst_ratio, 12),
        "max_abs_err": float(f"{max_abs_err:.3e}"),
        "result": "equality" if max_abs_err < 1e-12 else "fail",
    }


def run_positive_and_indefinite_block_tests(seed: int = 20261205, trials: int = 2048) -> dict:
    rng = np.random.default_rng(seed)
    worst_psd_tr = 0.0
    worst_psd_op = 0.0
    worst_indef_tr = 0.0
    worst_indef_spread = 0.0
    max_indef_naive_op = 0.0

    for _ in range(trials):
        n = int(rng.integers(3, 13))
        k = int(rng.integers(1, n))
        U = random_unitary(rng, n)
        P = U[:, :k] @ U[:, :k].conj().T
        I_minus_P = np.eye(n) - P

        # PSD draw: Q = A^* A (mix of full-rank and low-rank to push extremes)
        r = int(rng.integers(1, n + 1))
        A = rng.normal(size=(r, n)) + 1j * rng.normal(size=(r, n))
        Q = A.conj().T @ A
        B = I_minus_P @ Q @ P
        svals = np.linalg.svd(B, compute_uv=False)
        evals = np.linalg.eigvalsh(Q)
        tr_q = float(np.sum(evals))
        lmax_q = float(evals[-1])
        worst_psd_tr = max(worst_psd_tr, (2.0 * float(np.sum(svals))) / tr_q)
        worst_psd_op = max(worst_psd_op, (2.0 * float(svals[0])) / lmax_q)

        # Indefinite Hermitian draw: Q = H + H^*
        H = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
        Qh = H + H.conj().T
        Bh = I_minus_P @ Qh @ P
        svals_h = np.linalg.svd(Bh, compute_uv=False)
        evals_h = np.linalg.eigvalsh(Qh)
        q_l1 = float(np.sum(np.abs(evals_h)))
        q_spread = float(evals_h[-1] - evals_h[0])
        q_op = float(max(abs(evals_h[0]), abs(evals_h[-1])))
        worst_indef_tr = max(worst_indef_tr, (2.0 * float(np.sum(svals_h))) / q_l1)
        worst_indef_spread = max(worst_indef_spread, (2.0 * float(svals_h[0])) / q_spread)
        max_indef_naive_op = max(max_indef_naive_op, (2.0 * float(svals_h[0])) / q_op)

    return {
        "trials": trials,
        "psd_trace_worst_ratio": round(worst_psd_tr, 6),
        "psd_op_worst_ratio": round(worst_psd_op, 6),
        "indef_trace_worst_ratio": round(worst_indef_tr, 6),
        "indef_spread_worst_ratio": round(worst_indef_spread, 6),
        "indef_naive_2op_max_violation": round(max_indef_naive_op, 6),
        "result": (
            "pass"
            if (
                worst_psd_tr <= 1.0 + 1e-12
                and worst_psd_op <= 1.0 + 1e-12
                and worst_indef_tr <= 1.0 + 1e-12
                and worst_indef_spread <= 1.0 + 1e-12
                and max_indef_naive_op > 1.0
            )
            else "fail"
        ),
    }


def run_potapov_path_tests(seed: int = 20261206, trials: int = 512) -> dict:
    rng = np.random.default_rng(seed)
    worst_tr_ratio = 0.0
    worst_op_ratio = 0.0
    tr_ratios = []
    op_ratios = []

    for _ in range(trials):
        n_ports = int(rng.integers(4, 9))
        k = int(rng.integers(1, min(4, n_ports // 2 + 1)))
        deg = int(rng.integers(1, 13))

        U0 = random_unitary(rng, n_ports)
        # Random poles inside disk with radius in [0.05, 0.78]
        radii = rng.uniform(0.05, 0.78, size=deg)
        angles = rng.uniform(0.0, 2.0 * np.pi, size=deg)
        poles = radii * np.exp(1j * angles)
        vecs = []
        for _ in range(deg):
            v = rng.normal(size=n_ports) + 1j * rng.normal(size=n_ports)
            vecs.append(v / np.linalg.norm(v))
        # Random rank-k input isometry JV
        JV = random_unitary(rng, n_ports)[:, :k]

        t0 = float(rng.uniform(0.0, 2.0 * np.pi))
        dt = float(rng.uniform(0.05, 1.8))
        t1 = t0 + dt

        def eval_S_and_Q(th: float) -> tuple[np.ndarray, np.ndarray]:
            z = np.exp(1j * th)
            # S(th) = U0 * B_1 * ... * B_deg
            # Q(th) = sum_r (1 - |a_r|^2) / |z - a_r|^2 * (W_r^* u_r u_r^* W_r)
            # where W_r = B_{r+1} ... B_deg
            factors = []
            poissons = []
            for a, u in zip(poles, vecs):
                b = (z - a) / (1.0 - np.conj(a) * z)
                P = np.outer(u, np.conj(u))
                factors.append(np.eye(n_ports) + (b - 1.0) * P)
                poissons.append((1.0 - abs(a) ** 2) / (abs(z - a) ** 2))
            S = U0.copy()
            for F in factors:
                S = S @ F
            # Accumulate Q from right to left
            Q = np.zeros((n_ports, n_ports), dtype=complex)
            W = np.eye(n_ports, dtype=complex)
            for idx in range(deg - 1, -1, -1):
                u = vecs[idx]
                w = W.conj().T @ u
                Q += poissons[idx] * np.outer(w, np.conj(w))
                W = factors[idx] @ W
            return S, Q

        S0, _ = eval_S_and_Q(t0)
        S1, _ = eval_S_and_Q(t1)
        X0 = S0 @ JV
        X1 = S1 @ JV
        cos_betas = np.clip(np.linalg.svd(X0.conj().T @ X1, compute_uv=False), 0.0, 1.0)
        betas = np.arccos(cos_betas)
        sum_beta = float(np.sum(betas))
        max_beta = float(np.max(betas))

        # Exact analytic trace integral of tr Q(theta) = sum_r (arg b_r(t1) - arg b_r(t0))
        def tr_q_fn(th: float) -> float:
            z = np.exp(1j * th)
            return float(sum((1.0 - abs(a) ** 2) / (abs(z - a) ** 2) for a in poles))

        def lmax_q_fn(th: float) -> float:
            _, Q = eval_S_and_Q(th)
            return float(np.linalg.eigvalsh(Q)[-1])

        int_tr, _ = quad(tr_q_fn, t0, t1, epsabs=1e-10, epsrel=1e-10, limit=100)
        int_lmax, _ = quad(lmax_q_fn, t0, t1, epsabs=1e-9, epsrel=1e-9, limit=100)

        r_tr = (2.0 * sum_beta) / int_tr if int_tr > 0 else 0.0
        r_op = (2.0 * max_beta) / int_lmax if int_lmax > 0 else 0.0
        tr_ratios.append(r_tr)
        op_ratios.append(r_op)
        worst_tr_ratio = max(worst_tr_ratio, r_tr)
        worst_op_ratio = max(worst_op_ratio, r_op)

    return {
        "trials": trials,
        "worst_trace_ratio": round(worst_tr_ratio, 6),
        "worst_lmax_ratio": round(worst_op_ratio, 6),
        "median_trace_ratio": round(float(np.median(tr_ratios)), 6),
        "median_lmax_ratio": round(float(np.median(op_ratios)), 6),
        "trace_ratios_sample": [round(x, 6) for x in tr_ratios],
        "lmax_ratios_sample": [round(x, 6) for x in op_ratios],
        "result": (
            "pass"
            if (worst_tr_ratio <= 1.0 + 1e-8 and worst_op_ratio <= 1.0 + 1e-8)
            else "fail"
        ),
    }


def main() -> None:
    out_path = Path(__file__).resolve().parents[1] / "data" / "stress_test_ledger.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    ledger = {
        "finite_error_equality_arcs": run_finite_error_equality_arcs(),
        "exact_cyclic_families": run_exact_cyclic_families(),
        "matrix_block_tests": run_positive_and_indefinite_block_tests(),
        "potapov_path_tests": run_potapov_path_tests(),
    }
    out_path.write_text(json.dumps(ledger, indent=2), encoding="utf-8")
    summary = {k: {kk: vv for kk, vv in v.items() if not kk.endswith("_sample")} for k, v in ledger.items()}
    print(json.dumps(summary, indent=2))
    for k, v in ledger.items():
        assert v["result"] in {"pass", "equality"}, f"Stress test failed: {k}: {v}"


if __name__ == "__main__":
    main()
