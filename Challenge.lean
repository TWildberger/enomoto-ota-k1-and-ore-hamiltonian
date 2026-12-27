/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.

Verbatim upstream challenge theorem statement from `google-deepmind/formal-conjectures`:
  - `FormalConjectures/Paper/EnomotoOtaConjecture.lean`:
    `EnomotoOtaConjecture.enomoto_ota_conjecture.variants.k_eq_one`
-/
module


public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

@[expose] public section

section UpstreamDefsInlined

open SimpleGraph

namespace EnomotoOtaConjecture

/--
A finite simple graph `G` satisfies the **Ore degree-sum condition** `σ₂(G) ≥ b` if every pair
of distinct non-adjacent vertices has degree sum at least `b`.
-/
def OreDegreeCondition {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → b ≤ G.degree u + G.degree v

/--
A family of vertex sequences `p : (i : Fin k) → Fin (m i) → V` is an **endvertex path partition**
of `G` with prescribed start vertices `v : Fin k → V` and positive orders `m : Fin k → ℕ` if:
1. each sequence starts at `v i`,
2. consecutive vertices in each sequence are adjacent in `G`, and
3. the combined map `(i, j) ↦ p i j` is a bijection onto `V` (so the sequences form `k`
   vertex-disjoint simple paths partitioning `V`).
-/
def IsEndvertexPathPartition {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (v : Fin k → V) (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (p : (i : Fin k) → Fin (m i) → V) : Prop :=
  (∀ i, p i ⟨0, hm i⟩ = v i) ∧
  (∀ i (j : ℕ) (hj : j + 1 < m i),
    G.Adj (p i ⟨j, Nat.lt_of_succ_lt hj⟩) (p i ⟨j + 1, hj⟩)) ∧
  Function.Bijective (fun x : Σ i : Fin k, Fin (m i) => p x.1 x.2)

end EnomotoOtaConjecture

end UpstreamDefsInlined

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
