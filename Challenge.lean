/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.

Verbatim upstream challenge theorem statement from `google-deepmind/formal-conjectures`:
  - `FormalConjectures/Paper/EnomotoOtaConjecture.lean`:
    `EnomotoOtaConjecture.enomoto_ota_conjecture.variants.k_eq_one`
-/
module

public import UpstreamDefs

@[expose] public section

open SimpleGraph

namespace EnomotoOtaConjecture

/--
**The $k = 1$ case (Ore 1960):** Every graph on $n \ge 1$ vertices with $\sigma_2(G) \ge n$
admits a Hamiltonian path starting at any prescribed vertex.

*Reference:* [Or60].
-/
theorem enomoto_ota_conjecture.variants.k_eq_one :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (v : Fin 1 → V) (m : Fin 1 → ℕ) (hm : ∀ i, 0 < m i),
      (∑ i, m i = Fintype.card V) →
      OreDegreeCondition G (Fintype.card V) →
      ∃ p : (i : Fin 1) → Fin (m i) → V,
        IsEndvertexPathPartition G v m hm p := by
  sorry

end EnomotoOtaConjecture
