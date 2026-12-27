# Ore's Prescribed-Start Hamiltonian Path Theorem (Enomoto-Ota k = 1) and Hamiltonian Cycle Criterion

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)

Stock-`Mathlib` **Lean `v4.36.0`** formalization proving `EnomotoOtaConjecture.enomoto_ota_conjecture.variants.k_eq_one` in `FormalConjectures/Paper/EnomotoOtaConjecture.lean` alongside the companion Mathlib theorem `EnomotoOtaConjecture.isHamiltonian_of_oreDegreeCondition` (`0 sorry` outside `Challenge.lean`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Build & Fresh Kernel Verification

```bash
lake exe cache get
lake build Challenge Solution Audit
lake env leanchecker --fresh Solution
```
