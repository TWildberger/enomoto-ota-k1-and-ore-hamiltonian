/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Complete, zero-`sorry`, zero-`native_decide` proofs over stock Mathlib `v4.36.0` for
`FormalConjectures/Paper/EnomotoOtaConjecture.lean`:
  1. `EnomotoOtaConjecture.enomoto_ota_conjecture.variants.k_eq_one`
     (Ore 1960 prescribed-start Hamiltonian path theorem)
  2. `EnomotoOtaConjecture.isHamiltonian_of_oreDegreeCondition`
     (Ore 1960 Hamiltonian cycle theorem bridging directly to `SimpleGraph.IsHamiltonian`)
-/
module

public import UpstreamDefs

@[expose] public section

open SimpleGraph

namespace EnomotoOtaConjecture

/-! ### Indexed Simple Paths, Cycles, and Rotation on `Fin L → V` -/

private def IsSimplePath {V : Type*} (G : SimpleGraph V) {L : ℕ} (f : Fin L → V) : Prop :=
  Function.Injective f ∧
  ∀ (j : ℕ) (hj : j + 1 < L), G.Adj (f ⟨j, Nat.lt_of_succ_lt hj⟩) (f ⟨j + 1, hj⟩)

private def IsSimpleCycle {V : Type*} (G : SimpleGraph V) {L : ℕ} (hL : 0 < L)
    (c : Fin L → V) : Prop :=
  IsSimplePath G c ∧ G.Adj (c ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩) (c ⟨0, hL⟩)

private def shiftFin {L : ℕ} (r k : Fin L) : Fin L :=
  if h : r.1 + k.1 < L then ⟨r.1 + k.1, h⟩ else ⟨r.1 + k.1 - L, by omega⟩

private lemma shiftFin_injective {L : ℕ} (r : Fin L) : Function.Injective (shiftFin r) := by
  intro k₁ k₂ h
  dsimp [shiftFin] at h
  split_ifs at h with h1 h2 h2 <;> simp only [Fin.mk.injEq] at h <;> ext <;> omega

private lemma shiftFin_zero {L : ℕ} (hL : 0 < L) (r : Fin L) :
    shiftFin r ⟨0, hL⟩ = r := by
  dsimp [shiftFin]
  split_ifs with h
  · ext; simp
  · omega

private lemma rotateSimpleCycle {V : Type*} (G : SimpleGraph V) {L : ℕ} (hL : 0 < L)
    {c : Fin L → V} (hc : IsSimpleCycle G hL c) (r : Fin L) :
    IsSimpleCycle G hL (fun k => c (shiftFin r k)) := by
  refine ⟨⟨hc.1.1.comp (shiftFin_injective r), ?_⟩, ?_⟩
  · intro j hj
    dsimp only
    by_cases h1 : r.1 + j + 1 < L
    · have ha : shiftFin r ⟨j, Nat.lt_of_succ_lt hj⟩ = ⟨r.1 + j, by omega⟩ := by
        dsimp [shiftFin]
        split_ifs
        · rfl
        · omega
      have hb : shiftFin r ⟨j + 1, hj⟩ = ⟨r.1 + j + 1, h1⟩ := by
        dsimp [shiftFin]
        split_ifs
        · rfl
        · omega
      rw [ha, hb]
      exact hc.1.2 (r.1 + j) h1
    · by_cases h2 : r.1 + j + 1 = L
      · have ha : shiftFin r ⟨j, Nat.lt_of_succ_lt hj⟩ =
            ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ := by
          dsimp [shiftFin]; split_ifs <;> ext <;> dsimp <;> omega
        have hb : shiftFin r ⟨j + 1, hj⟩ = ⟨0, hL⟩ := by
          dsimp [shiftFin]; split_ifs <;> ext <;> dsimp <;> omega
        rw [ha, hb]
        exact hc.2
      · have hlt : (r.1 + j - L) + 1 < L := by omega
        have ha : shiftFin r ⟨j, Nat.lt_of_succ_lt hj⟩ =
            ⟨r.1 + j - L, Nat.lt_of_succ_lt hlt⟩ := by
          dsimp [shiftFin]
          split_ifs
          · omega
          · rfl
        have hb : shiftFin r ⟨j + 1, hj⟩ = ⟨(r.1 + j - L) + 1, hlt⟩ := by
          dsimp [shiftFin]
          split_ifs
          · omega
          · ext; dsimp; omega
        rw [ha, hb]
        exact hc.1.2 (r.1 + j - L) hlt
  · dsimp only
    rw [shiftFin_zero hL r]
    by_cases hr0 : r.1 = 0
    · have ha : shiftFin r ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ =
          ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ := by
        dsimp [shiftFin]; split_ifs <;> ext <;> dsimp <;> omega
      have hb : r = ⟨0, hL⟩ := by ext; exact hr0
      rw [ha, hb]
      exact hc.2
    · have hlt : (r.1 - 1) + 1 < L := by omega
      have ha : shiftFin r ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ =
          ⟨r.1 - 1, Nat.lt_of_succ_lt hlt⟩ := by
        dsimp [shiftFin]; split_ifs <;> ext <;> dsimp <;> omega
      have hb : c r = c ⟨(r.1 - 1) + 1, hlt⟩ := by congr 1; ext; dsimp; omega
      rw [ha, hb]
      exact hc.1.2 (r.1 - 1) hlt

private def prependVertex {V : Type*} {L : ℕ} (z : V) (f : Fin L → V) (k : Fin (L + 1)) : V :=
  if hk : k.1 = 0 then z else f ⟨k.1 - 1, by omega⟩

private lemma isSimplePath_prependVertex {V : Type*} (G : SimpleGraph V) {L : ℕ} (hL : 0 < L)
    {f : Fin L → V} (hf : IsSimplePath G f) {z : V}
    (hz : ∀ k : Fin L, f k ≠ z) (hadj : G.Adj z (f ⟨0, hL⟩)) :
    IsSimplePath G (prependVertex z f) := by
  constructor
  · intro k₁ k₂ h
    dsimp [prependVertex] at h
    split_ifs at h with h1 h2 h2
    · ext; omega
    · exfalso; exact hz ⟨k₂.1 - 1, by omega⟩ h.symm
    · exfalso; exact hz ⟨k₁.1 - 1, by omega⟩ h
    · have hk := hf.1 h
      simp only [Fin.mk.injEq] at hk
      ext; omega
  · intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      have h0 : prependVertex z f ⟨0, Nat.lt_of_succ_lt hj⟩ = z := rfl
      have h1 : prependVertex z f ⟨1, hj⟩ = f ⟨0, hL⟩ := rfl
      rw [h0, h1]
      exact hadj
    · have hlt : (j - 1) + 1 < L := by omega
      have ha : prependVertex z f ⟨j, Nat.lt_of_succ_lt hj⟩ =
          f ⟨j - 1, Nat.lt_of_succ_lt hlt⟩ := by
        dsimp [prependVertex]
        split_ifs
        rfl
      have hb : prependVertex z f ⟨j + 1, hj⟩ = f ⟨(j - 1) + 1, hlt⟩ := by
        dsimp [prependVertex]
        congr 1; ext; dsimp; omega
      rw [ha, hb]
      exact hf.2 (j - 1) hlt

private def appendVertex {V : Type*} {L : ℕ} (f : Fin L → V) (z : V) (k : Fin (L + 1)) : V :=
  if hk : k.1 < L then f ⟨k.1, hk⟩ else z

private lemma isSimplePath_appendVertex {V : Type*} (G : SimpleGraph V) {L : ℕ} (hL : 0 < L)
    {f : Fin L → V} (hf : IsSimplePath G f) {z : V}
    (hz : ∀ k : Fin L, f k ≠ z)
    (hadj : G.Adj (f ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩) z) :
    IsSimplePath G (appendVertex f z) := by
  constructor
  · intro k₁ k₂ h
    dsimp [appendVertex] at h
    split_ifs at h with h1 h2 h2
    · have hk := hf.1 h
      simp only [Fin.mk.injEq] at hk
      ext; exact hk
    · exfalso; exact hz ⟨k₁.1, h1⟩ h
    · exfalso; exact hz ⟨k₂.1, h2⟩ h.symm
    · ext; omega
  · intro j hj
    by_cases hjl : j + 1 < L
    · have ha : appendVertex f z ⟨j, Nat.lt_of_succ_lt hj⟩ =
          f ⟨j, Nat.lt_of_succ_lt hjl⟩ := by
        dsimp [appendVertex]; split_ifs <;> first | rfl | omega
      have hb : appendVertex f z ⟨j + 1, hj⟩ = f ⟨j + 1, hjl⟩ := by
        dsimp [appendVertex]; split_ifs; rfl
      rw [ha, hb]
      exact hf.2 j hjl
    · have ha : appendVertex f z ⟨j, Nat.lt_of_succ_lt hj⟩ =
          f ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ := by
        dsimp [appendVertex]
        split_ifs
        · congr 1; ext; dsimp; omega
        · omega
      have hb : appendVertex f z ⟨j + 1, hj⟩ = z := by
        dsimp [appendVertex]
        split_ifs
        rfl
      rw [ha, hb]
      exact hadj

/-! ### Ore Crossover & Path-Extension Lemmas -/

private lemma degree_le_card_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    G.degree x ≤ Fintype.card V - 1 := by
  rw [← G.card_neighborFinset_eq_degree]
  have hsub : G.neighborFinset x ⊆ Finset.univ.erase x := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu).symm, Finset.mem_univ u⟩
  calc (G.neighborFinset x).card
    _ ≤ (Finset.univ.erase x).card := Finset.card_le_card hsub
    _ = Fintype.card V - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ x)]

private lemma exists_adj_of_two_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) (hore : OreDegreeCondition G (Fintype.card V))
    (x : V) : ∃ y : V, G.Adj x y := by
  have herase : 0 < (Finset.univ.erase x).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp herase
  have hyx : x ≠ y := (Finset.mem_erase.mp hy).1.symm
  by_cases hadj : G.Adj x y
  · exact ⟨y, hadj⟩
  · have hsum := hore hyx hadj
    have hdegy := degree_le_card_sub_one G y
    have hdegx : 0 < G.degree x := by omega
    rw [← G.card_neighborFinset_eq_degree] at hdegx
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hdegx
    exact ⟨w, (SimpleGraph.mem_neighborFinset G x w).mp hw⟩

/-- Ore's crossover argument: any simple path of order `L ≥ 2` whose two endpoints have all
their neighbors inside the path can be closed (by suffix reversal) into a simple `L`-cycle. -/
private lemma closePathToCycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hore : OreDegreeCondition G (Fintype.card V))
    {L : ℕ} (hL2 : 2 ≤ L) {f : Fin L → V} (hf : IsSimplePath G f)
    (h0_in : ∀ u, G.Adj (f ⟨0, by omega⟩) u → ∃ k : Fin L, f k = u)
    (hlast_in : ∀ u, G.Adj (f ⟨L - 1, by omega⟩) u → ∃ k : Fin L, f k = u) :
    ∃ c : Fin L → V, IsSimpleCycle G (by omega) c := by
  have hLpos : 0 < L := by omega
  have hLn : L ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_injective f hf.1
  let x₀ : V := f ⟨0, hLpos⟩
  let x₁ : V := f ⟨L - 1, Nat.sub_lt hLpos Nat.zero_lt_one⟩
  by_cases hadj : G.Adj x₁ x₀
  · exact ⟨f, hf, hadj⟩
  · have hne : x₀ ≠ x₁ := by
      intro h
      have hk := hf.1 h
      simp only [Fin.mk.injEq] at hk
      omega
    have hnot01 : ¬ G.Adj x₀ x₁ := fun h => hadj h.symm
    have hore01 : Fintype.card V ≤ G.degree x₀ + G.degree x₁ := hore hne hnot01
    let A : Finset (Fin (L - 1)) :=
      Finset.univ.filter (fun i : Fin (L - 1) => G.Adj x₀ (f ⟨i.1 + 1, by omega⟩))
    let B : Finset (Fin (L - 1)) :=
      Finset.univ.filter (fun i : Fin (L - 1) => G.Adj x₁ (f ⟨i.1, by omega⟩))
    let φ : Fin (L - 1) → V := fun i => f ⟨i.1 + 1, by omega⟩
    have hφ_inj : Function.Injective φ := by
      intro i₁ i₂ h
      have hk := hf.1 h
      simp only [Fin.mk.injEq] at hk
      ext; omega
    have hdeg0 : G.degree x₀ ≤ A.card := by
      rw [← G.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective A hφ_inj]
      apply Finset.card_le_card
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      obtain ⟨k, rfl⟩ := h0_in u hu
      have hk0 : k.1 ≠ 0 := by
        intro h0
        have hkx : f k = x₀ := by congr 1; ext; exact h0
        rw [hkx] at hu
        exact G.ne_of_adj hu rfl
      refine Finset.mem_image.mpr ⟨⟨k.1 - 1, by omega⟩, ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        convert hu using 2
        ext; dsimp; omega
      · dsimp [φ]; congr 1; ext; dsimp; omega
    let ψ : Fin (L - 1) → V := fun i => f ⟨i.1, by omega⟩
    have hψ_inj : Function.Injective ψ := by
      intro i₁ i₂ h
      have hk := hf.1 h
      simp only [Fin.mk.injEq] at hk
      ext; exact hk
    have hdeg1 : G.degree x₁ ≤ B.card := by
      rw [← G.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective B hψ_inj]
      apply Finset.card_le_card
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      obtain ⟨k, rfl⟩ := hlast_in u hu
      have hkl : k.1 ≠ L - 1 := by
        intro hl
        have hkx : f k = x₁ := by congr 1; ext; exact hl
        rw [hkx] at hu
        exact G.ne_of_adj hu rfl
      refine Finset.mem_image.mpr ⟨⟨k.1, by omega⟩, ?_, ?_⟩
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hu
      · rfl
    have hunion : (A ∪ B).card ≤ L - 1 := by
      calc (A ∪ B).card
        _ ≤ (Finset.univ : Finset (Fin (L - 1))).card := Finset.card_le_univ _
        _ = L - 1 := by simp
    have hinter_eq := Finset.card_union_add_card_inter A B
    have hinter_pos : 0 < (A ∩ B).card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hinter_pos
    have hiA : G.Adj x₀ (f ⟨i.1 + 1, by omega⟩) := by
      have := (Finset.mem_inter.mp hi).1
      simpa [A] using this
    have hiB : G.Adj x₁ (f ⟨i.1, by omega⟩) := by
      have := (Finset.mem_inter.mp hi).2
      simpa [B] using this
    let revIdx : Fin L → Fin L := fun k =>
      if h : k.1 ≤ i.1 then k else ⟨L - 1 - (k.1 - (i.1 + 1)), by omega⟩
    have hrev_invol : Function.Involutive revIdx := by
      intro k
      have hi_lt := i.2
      have hk_lt := k.2
      by_cases hk : k.1 ≤ i.1
      · have h1 : revIdx k = k := by dsimp [revIdx]; split_ifs; rfl
        rw [h1, h1]
      · have h1 : revIdx k = ⟨L - 1 - (k.1 - (i.1 + 1)), by omega⟩ := by
          dsimp [revIdx]; split_ifs; rfl
        rw [h1]
        dsimp [revIdx]
        split_ifs <;> ext <;> dsimp <;> omega
    refine ⟨fun k => f (revIdx k), ⟨⟨hf.1.comp hrev_invol.injective, ?_⟩, ?_⟩⟩
    · intro j hj
      dsimp only
      by_cases h1 : j + 1 ≤ i.1
      · have ha : revIdx ⟨j, Nat.lt_of_succ_lt hj⟩ = ⟨j, Nat.lt_of_succ_lt hj⟩ := by
          dsimp [revIdx]
          split_ifs
          · rfl
          · omega
        have hb : revIdx ⟨j + 1, hj⟩ = ⟨j + 1, hj⟩ := by
          dsimp [revIdx]; split_ifs; rfl
        rw [ha, hb]
        exact hf.2 j hj
      · by_cases h2 : j = i.1
        · have ha : revIdx ⟨j, Nat.lt_of_succ_lt hj⟩ = ⟨i.1, by omega⟩ := by
            dsimp [revIdx]; split_ifs <;> ext <;> dsimp <;> omega
          have hb : revIdx ⟨j + 1, hj⟩ = ⟨L - 1, Nat.sub_lt hLpos Nat.zero_lt_one⟩ := by
            dsimp [revIdx]; split_ifs; ext; dsimp; omega
          rw [ha, hb]
          exact hiB.symm
        · have hlt : (L - 1 - ((j + 1) - (i.1 + 1))) + 1 < L := by omega
          have ha : revIdx ⟨j, Nat.lt_of_succ_lt hj⟩ =
              ⟨(L - 1 - ((j + 1) - (i.1 + 1))) + 1, hlt⟩ := by
            dsimp [revIdx]; split_ifs <;> ext <;> dsimp <;> omega
          have hb : revIdx ⟨j + 1, hj⟩ =
              ⟨L - 1 - ((j + 1) - (i.1 + 1)), Nat.lt_of_succ_lt hlt⟩ := by
            dsimp [revIdx]; split_ifs; rfl
          rw [ha, hb]
          exact (hf.2 (L - 1 - ((j + 1) - (i.1 + 1))) hlt).symm
    · dsimp only
      have ha : revIdx ⟨L - 1, Nat.sub_lt hLpos Nat.zero_lt_one⟩ = ⟨i.1 + 1, by omega⟩ := by
        dsimp [revIdx]; split_ifs <;> ext <;> dsimp <;> omega
      have hb : revIdx ⟨0, hLpos⟩ = ⟨0, hLpos⟩ := rfl
      rw [ha, hb]
      exact hiA.symm

/-- Under Ore's degree-sum condition, any simple path of order `1 ≤ L < |V|` can be extended to
a simple path of order `L + 1`. -/
private lemma extendSimplePath {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hore : OreDegreeCondition G (Fintype.card V))
    {L : ℕ} (hL1 : 1 ≤ L) (hLn : L < Fintype.card V)
    {f : Fin L → V} (hf : IsSimplePath G f) :
    ∃ f' : Fin (L + 1) → V, IsSimplePath G f' := by
  have hLpos : 0 < L := by omega
  by_cases hL_eq1 : L = 1
  · subst hL_eq1
    obtain ⟨w, hw⟩ := exists_adj_of_two_le_card G (by omega) hore (f ⟨0, Nat.zero_lt_one⟩)
    have hne : ∀ k : Fin 1, f k ≠ w := by
      intro k hk
      have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim k _
      rw [hk0] at hk
      rw [hk] at hw
      exact G.ne_of_adj hw rfl
    exact ⟨appendVertex f w, isSimplePath_appendVertex G Nat.zero_lt_one hf hne hw⟩
  · have hL2 : 2 ≤ L := by omega
    by_cases h0_out : ∃ u, G.Adj (f ⟨0, hLpos⟩) u ∧ ∀ k : Fin L, f k ≠ u
    · obtain ⟨z, hadj, hz⟩ := h0_out
      exact ⟨prependVertex z f, isSimplePath_prependVertex G hLpos hf hz hadj.symm⟩
    · by_cases hlast_out :
        ∃ u, G.Adj (f ⟨L - 1, Nat.sub_lt hLpos Nat.zero_lt_one⟩) u ∧ ∀ k : Fin L, f k ≠ u
      · obtain ⟨z, hadj, hz⟩ := hlast_out
        exact ⟨appendVertex f z, isSimplePath_appendVertex G hLpos hf hz hadj⟩
      · have h0_in : ∀ u, G.Adj (f ⟨0, hLpos⟩) u → ∃ k : Fin L, f k = u := by
          intro u hu
          by_contra hno
          exact h0_out ⟨u, hu, fun k hk => hno ⟨k, hk⟩⟩
        have hlast_in :
            ∀ u, G.Adj (f ⟨L - 1, Nat.sub_lt hLpos Nat.zero_lt_one⟩) u →
              ∃ k : Fin L, f k = u := by
          intro u hu
          by_contra hno
          exact hlast_out ⟨u, hu, fun k hk => hno ⟨k, hk⟩⟩
        obtain ⟨c, hc⟩ := closePathToCycle G hore hL2 hf h0_in hlast_in
        let S : Finset V := Finset.univ.image c
        have hScard : S.card = L := by
          simp [S, Finset.card_image_of_injective _ hc.1.1]
        by_cases hconn : ∃ (r : Fin L) (z : V), z ∉ S ∧ G.Adj z (c r)
        · obtain ⟨r, z, hzS, hadj⟩ := hconn
          let c' : Fin L → V := fun k => c (shiftFin r k)
          have hc' : IsSimpleCycle G hLpos c' := rotateSimpleCycle G hLpos hc r
          have hc'0 : c' ⟨0, hLpos⟩ = c r := by
            dsimp [c']
            rw [shiftFin_zero hLpos r]
          have hzc' : ∀ k : Fin L, c' k ≠ z := by
            intro k hk
            apply hzS
            rw [← hk]
            exact Finset.mem_image.mpr ⟨shiftFin r k, Finset.mem_univ _, rfl⟩
          refine ⟨prependVertex z c', isSimplePath_prependVertex G hLpos hc'.1 hzc' ?_⟩
          rw [hc'0]
          exact hadj
        · exfalso
          have hsdiff_card : (Finset.univ \ S).card = Fintype.card V - L := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hScard]
          have hsdiff_pos : 0 < (Finset.univ \ S).card := by omega
          obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp hsdiff_pos
          have hzS : z ∉ S := (Finset.mem_sdiff.mp hz_mem).2
          let r₀ : Fin L := ⟨0, hLpos⟩
          have hcr₀S : c r₀ ∈ S := Finset.mem_image.mpr ⟨r₀, Finset.mem_univ _, rfl⟩
          have hzne : z ≠ c r₀ := fun h => hzS (h ▸ hcr₀S)
          have hnot_adj : ¬ G.Adj z (c r₀) := fun hadj => hconn ⟨r₀, z, hzS, hadj⟩
          have hsum := hore hzne hnot_adj
          have hdeg_c : G.degree (c r₀) ≤ L - 1 := by
            rw [← G.card_neighborFinset_eq_degree]
            have hsub : G.neighborFinset (c r₀) ⊆ S.erase (c r₀) := by
              intro u hu
              rw [SimpleGraph.mem_neighborFinset] at hu
              refine Finset.mem_erase.mpr ⟨(G.ne_of_adj hu).symm, ?_⟩
              by_contra huS
              exact hconn ⟨r₀, u, huS, hu.symm⟩
            calc (G.neighborFinset (c r₀)).card
              _ ≤ (S.erase (c r₀)).card := Finset.card_le_card hsub
              _ = L - 1 := by rw [Finset.card_erase_of_mem hcr₀S, hScard]
          have hdeg_z : G.degree z ≤ Fintype.card V - L - 1 := by
            rw [← G.card_neighborFinset_eq_degree]
            have hsub : G.neighborFinset z ⊆ (Finset.univ \ S).erase z := by
              intro u hu
              rw [SimpleGraph.mem_neighborFinset] at hu
              refine Finset.mem_erase.mpr ⟨(G.ne_of_adj hu).symm, ?_⟩
              rw [Finset.mem_sdiff]
              refine ⟨Finset.mem_univ u, ?_⟩
              intro huS
              obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp huS
              exact hconn ⟨r, z, hzS, hu⟩
            calc (G.neighborFinset z).card
              _ ≤ ((Finset.univ \ S).erase z).card := Finset.card_le_card hsub
              _ = Fintype.card V - L - 1 := by
                rw [Finset.card_erase_of_mem hz_mem, hsdiff_card]
          omega

private lemma extendSimplePath_to_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hore : OreDegreeCondition G (Fintype.card V)) :
    ∀ (d L : ℕ), 1 ≤ L → L + d = Fintype.card V →
      (∃ f : Fin L → V, IsSimplePath G f) →
      ∃ f : Fin (Fintype.card V) → V, IsSimplePath G f
  | 0, L, _, hLd, ⟨f, hf⟩ => by
      have hEq : L = Fintype.card V := by omega
      subst hEq
      exact ⟨f, hf⟩
  | d + 1, L, hL1, hLd, ⟨f, hf⟩ => by
      obtain ⟨f', hf'⟩ := extendSimplePath G hore hL1 (by omega) hf
      exact extendSimplePath_to_card G hore d (L + 1) (by omega) (by omega) ⟨f', hf'⟩

private lemma exists_hamiltonian_simpleCycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 3 ≤ Fintype.card V) (hore : OreDegreeCondition G (Fintype.card V)) :
    ∃ c : Fin (Fintype.card V) → V, IsSimpleCycle G (by omega) c := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  have h1 : IsSimplePath G (fun _ : Fin 1 => v₀) := by
    refine ⟨fun i j _ => Subsingleton.elim i j, ?_⟩
    intro j hj
    omega
  obtain ⟨f, hf⟩ :=
    extendSimplePath_to_card G hore (Fintype.card V - 1) 1 (le_refl 1) (by omega) ⟨_, h1⟩
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hf.1, by simp⟩
  exact closePathToCycle G hore (by omega) hf
    (fun u _ => hbij.2 u) (fun u _ => hbij.2 u)

/-! ### Companion Theorem: Ore's Hamiltonian Cycle Theorem (`SimpleGraph.IsHamiltonian`) -/

private lemma adj_of_fin_sub_val_eq_one {V : Type*} (G : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n)
    {c : Fin n → V} (hc : IsSimpleCycle G (by omega) c) {u v : Fin n}
    (h : (u - v).val = 1) : G.Adj (c u) (c v) := by
  rw [Fin.sub_def] at h
  dsimp at h
  by_cases hlt : n - v.1 + u.1 < n
  · rw [Nat.mod_eq_of_lt hlt] at h
    have hu0 : u = ⟨0, by omega⟩ := by ext; dsimp; omega
    have hvn : v = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
    rw [hu0, hvn]
    exact hc.2.symm
  · have hsub_lt : n - v.1 + u.1 - n < n := by omega
    rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp hlt), Nat.mod_eq_of_lt hsub_lt] at h
    have hv_lt : v.1 + 1 < n := by omega
    have hu_eq : u = ⟨v.1 + 1, hv_lt⟩ := by ext; dsimp; omega
    rw [hu_eq]
    exact (hc.1.2 v.1 hv_lt).symm

/--
**Ore's Theorem (1960):** Every finite simple graph `G` on `n ≥ 3` vertices satisfying
`OreDegreeCondition G (Fintype.card V)` (`deg u + deg v ≥ |V|` for all distinct non-adjacent
vertices `u, v`) is Hamiltonian (`G.IsHamiltonian`).
-/
theorem isHamiltonian_of_oreDegreeCondition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 3 ≤ Fintype.card V) (hore : OreDegreeCondition G (Fintype.card V)) :
    G.IsHamiltonian := by
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hcard]
  obtain ⟨c, hc⟩ := exists_hamiltonian_simpleCycle G hcard hore
  refine ⟨⟨⟨c, ?_⟩, hc.1.1⟩⟩
  intro u v huv
  rw [SimpleGraph.cycleGraph_adj'] at huv
  rcases huv with h1 | h2
  · exact adj_of_fin_sub_val_eq_one G hcard hc h1
  · exact (adj_of_fin_sub_val_eq_one G hcard hc h2).symm

/-! ### Main Challenge Theorem: `enomoto_ota_conjecture.variants.k_eq_one` -/

private lemma exists_prescribed_hamiltonian_simplePath {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpos : 0 < Fintype.card V) (hore : OreDegreeCondition G (Fintype.card V)) (v₀ : V) :
    ∃ f : Fin (Fintype.card V) → V, IsSimplePath G f ∧ f ⟨0, hpos⟩ = v₀ := by
  by_cases h1 : Fintype.card V = 1
  · refine ⟨fun _ => v₀, ⟨?_, ?_⟩, rfl⟩
    · intro i j _
      have : Fintype.card (Fin (Fintype.card V)) = 1 := by simp [h1]
      have : Subsingleton (Fin (Fintype.card V)) :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim i j
    · intro j hj
      omega
  · by_cases h2 : Fintype.card V = 2
    · obtain ⟨w, hw⟩ := exists_adj_of_two_le_card G (by omega) hore v₀
      have hvw : v₀ ≠ w := G.ne_of_adj hw
      let f : Fin (Fintype.card V) → V := fun k => if k.1 = 0 then v₀ else w
      refine ⟨f, ⟨?_, ?_⟩, rfl⟩
      · intro k₁ k₂ hfk
        dsimp [f] at hfk
        split_ifs at hfk with hk1 hk2 hk2
        · ext; omega
        · exact absurd hfk hvw
        · exact absurd hfk.symm hvw
        · ext; omega
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        have ha : f ⟨0, Nat.lt_of_succ_lt hj⟩ = v₀ := rfl
        have hb : f ⟨1, hj⟩ = w := rfl
        rw [ha, hb]
        exact hw
    · have hcard3 : 3 ≤ Fintype.card V := by omega
      obtain ⟨c, hc⟩ := exists_hamiltonian_simpleCycle G hcard3 hore
      have hbij : Function.Bijective c := by
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨hc.1.1, by simp⟩
      obtain ⟨r, hr⟩ := hbij.2 v₀
      let c' : Fin (Fintype.card V) → V := fun k => c (shiftFin r k)
      have hc' : IsSimpleCycle G hpos c' := rotateSimpleCycle G hpos hc r
      refine ⟨c', hc'.1, ?_⟩
      dsimp [c']
      rw [shiftFin_zero hpos r, hr]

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
  intro V _ G _ v m hm hsum hore
  classical
  have hm0 : m 0 = Fintype.card V := by simpa using hsum
  have hpos : 0 < Fintype.card V := hm0 ▸ hm 0
  obtain ⟨f, hf, hf0⟩ := exists_prescribed_hamiltonian_simplePath G hpos hore (v 0)
  have hmi_eq : ∀ i : Fin 1, m i = Fintype.card V := fun i => by
    rw [Subsingleton.elim i 0, hm0]
  let p : (i : Fin 1) → Fin (m i) → V := fun i k =>
    f ⟨k.1, hmi_eq i ▸ k.2⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact hf0
  · intro i j hj
    exact hf.2 j (hmi_eq i ▸ hj)
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hp
      have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂
      subst hi
      have hk := hf.1 hp
      simp only [Fin.mk.injEq] at hk
      congr 1
      ext
      exact hk
    · simp [hm0]

end EnomotoOtaConjecture
