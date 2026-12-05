# Every Spectral Switch Costs Memory: Sharp Robust Wigner–Smith Speed Limits for Passive Quantum Networks (v2)

- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)
- **Canonical AIRR.SCIENCE Record:** [https://airr.science/papers/ARR-2026-6352FQW52B9AGB8Z/](https://airr.science/papers/ARR-2026-6352FQW52B9AGB8Z/) (`v2`)
- **License:** MIT (`LICENSE`)

## Overview

This repository accompanies version 2 of `ARR-2026-6352FQW52B9AGB8Z`, proving sharp finite-error frequency-domain Wigner–Smith action, essential-supremum peak-delay, and McMillan-degree speed limits for passive quantum networks from ordered boundary leakage alone (without exact transmission zeros, pole fitting, or analytic continuation).

## Three-Layer Verification Architecture

1. **Standalone Zero-Mathlib Lean 4.36.0 (`lean/SpectralSwitchMemory.lean`, `lean/AuditAxioms.lean`):**
   - 27 machine-checked declarations compiled with `lean -DwarningAsError=true`.
   - `0 sorry`, `0 warnings`, `0 native_decide`, `0 custom axioms` (standard Lean kernel axioms `propext`, `Classical.choice`, `Quot.sound` only).
   - Formally proves exact Gaussian-integer algebra, non-overlapping uncertainty-cone equivalence ($\varepsilon_p^2 + \varepsilon_s^2 < 1$), Hermitian reflection extraction, spectral-spread and PSD off-diagonal block bounds (plus Pauli-$\sigma_x$ indefinite sharpness witness), rank-$k$ trace sum bounds, multi-arc additivity, zero-error/combined degree floors, interferometric unitarity and exact saturation, fail-closed Weyl tomography propagation, and the $N=4, m=2, k=1$ unprojected reservoir counterexample.
2. **AST-Audited Zero-Float Symbolic SymPy Verifier (`verification/verify_zero_float.py`, `tests/test_zero_float.py`):**
   - Strict AST audit banning floating-point literals, `float()`/`evalf()` calls, and `numpy`/`scipy`/`math` imports.
   - `pytest -W error` (6/6 tests passing, 12/12 exact symbolic checks).
3. **Separated Numerical Adversarial Stress Tests (`verification/numerical_stress_test.py`, `data/stress_test_ledger.json`):**
   - 15 finite-error equality arcs, 4 exact cyclic families, 2,048 dense complex PSD matrices, 2,048 indefinite complex Hermitian matrices (validating both the universal trace-norm/spectral-spread bounds and the failure of naive factor-2 without positivity), and 512 random Blaschke–Potapov paths (up to 12 factors, $k \in \{1, 2, 3\}$).

## Reproducing All Audits

```bash
# Layer 1: Lean 4.36.0 build and axiom audit
cd lean
lean -DwarningAsError=true -o SpectralSwitchMemory.olean SpectralSwitchMemory.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..

# Layer 2: AST-audited zero-float SymPy verifier
PYTHONPATH=. pytest -W error -v tests/test_zero_float.py
python verification/verify_zero_float.py

# Layer 3: Separated numerical adversarial stress tests & vector figures
python verification/numerical_stress_test.py
python figures/make_figures.py
```

See [VERIFICATION.md](VERIFICATION.md) for the complete declaration-by-declaration mapping to manuscript theorems.
