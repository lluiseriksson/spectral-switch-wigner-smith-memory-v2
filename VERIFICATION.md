# Verification Map (`ARR-2026-6352FQW52B9AGB8Z`, v2)

## 1. Standalone Lean 4.36.0 Formalization

- Toolchain: Lean `4.36.0` (standalone, zero Mathlib, zero external Lake packages).
- Flags: `lean -DwarningAsError=true`.
- Metrics: **27 audited declarations**, `0 sorry`, `0 warnings`, `0 native_decide`, `0 custom axioms`.

| Lean 4 Declaration | Manuscript Reference | Scope Verified |
|---|---|---|
| `GInt.normSq_nonneg`, `normSq_conj`, `normSq_mul`, `mul_conj`, `parallelogram_normSq` | Preliminaries / Sec. 5 | Exact $\mathbb{Z}[i]$ norm and parallelogram algebra |
| `cone_nonoverlap_algebraic_identity`, `endpoint_overlap_pythagorean`, `strict_admissibility_iff_sum_sq_lt`, `overlap_bound_monotone_sq` | Prop. 2.1, Lemma 3.1 | Polynomial non-overlap equivalence $\varepsilon_p^2+\varepsilon_s^2<1$, $\rho^2+\sin^2\alpha=1$, monotonicity |
| `Herm2.reflection_extracts_off_diag` | Lemma 3.3(a) | Universal reflection identity $Q - UQU = 2(B+B^*)$ (no positivity) |
| `Herm2.herm_off_diag_le_half_spread_sq` | Lemma 3.3(a), Rem. 4.6 | Sharp spectral-spread bound $4|b|^2 \le (M-m)^2$ for general Hermitian $Q$ |
| `Herm2.psd_off_diag_le_half_trace_sq`, `psd_off_diag_le_half_lmax_sq` | Lemma 3.3(b) | Sharp PSD trace and operator-norm off-diagonal bounds |
| `Herm2.pauliX_indefinite_sharpness` | Lemma 3.3(a), Rem. 4.6 | Indefinite $\sigma_x$ witness saturating spread/trace and violating $2\|B\|_{\mathrm{op}}\le\|Q\|_{\mathrm{op}}$ |
| `Herm2.interferometricScaledQ_saturates_all` | Prop. 5.1 | Simultaneous saturation of PSD trace and $\lambda_{\max}$ bounds by $Q_{1,M}$ |
| `rank_k_trace_block_bound` | Lemma 3.3(b) | Rank-$k$ diagonalized PSD trace-sum inequality |
| `additive_multi_arc_action`, `robust_degree_law_cleared`, `zero_error_degree_law`, `combined_degree_floor` | Thm. 4.2, Cor. 4.3, Prop. 4.4 | Multi-arc additivity, cleared-denominator degree certificate, zero-error $n \ge Mk$, combined floor |
| `interferometric_unitarity`, `interferometric_exact_pass`, `interferometric_exact_stop` | Prop. 5.1, Prop. 5.2 | Exact unitarity and exact pass/stop behavior of $G(z), C(z)$ |
| `tomography_pass_leakage_fail_closed`, `tomography_stop_leakage_fail_closed` | Prop. 6.1 | Fail-closed Weyl inflation for both pass and stop leakages |
| `reservoir_projected_rate_bounds`, `unprojected_reservoir_counterexample_m2_k1` | Prop. 7.1 | Projected $\Gamma_{G,V}$ bounds and exact $N=4,m=2,k=1$ unprojected counterexample |

**Analytic Boundary Disclosure:** Continuous Lebesgue integration, metric-space absolute continuity on $\mathrm{Gr}(k,\mathbb{C}^N)$ (Lemma 3.2), and the Blaschke–Potapov winding integral $\int_{\mathbb{T}} \operatorname{tr} Q = 2\pi n$ are proved analytically in the manuscript rather than formalized in zero-Mathlib Lean.

## 2. AST-Audited Zero-Float Exact SymPy Verifier

- Script: `verification/verify_zero_float.py`
- Test suite: `tests/test_zero_float.py` (`pytest -W error`: **6/6 passed**, **12/12 exact symbolic checks passed**).
- AST enforcement: `test_ast_zero_float_strict` rejects any `float`/`complex` literal, `float()`/`evalf()` call, or `numpy`/`scipy`/`math`/`cmath`/`mpmath` import.

## 3. Separated Numerical Adversarial Stress Tests

- Script: `verification/numerical_stress_test.py`
- Frozen ledger: `data/stress_test_ledger.json`
- Summary: 15 finite-error equality arcs (`1.000000`), 4 exact cyclic families (`1.000000`), 2,048 PSD matrices (`0.999999` trace, `0.999999` op), 2,048 indefinite Hermitian matrices (`0.966372` trace, `0.995925` spread, `1.960926` naive 2-op violation confirming Remark 4.6), and 512 random Blaschke–Potapov paths (`0.996958` trace and proper-delay worst ratios).
