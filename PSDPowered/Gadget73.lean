/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.Reduction
public import PSDPowered.GramTools

/-!
# The two-prism gadget of Theorem 7.3 (Paper III): combinatorial identities

For a graph `H` on `W` and a type `C` of *copies* with owners `own : C → W` (in the paper, `d_v`
copies of each vertex `v`, so `|C| = 2m`), the gadget graph on `Fin 3 ⊕ (C × Fin 2 × Fin 3)` has
the palette `a_j = inl j` and, in each copy `c`, the triples `b_i = inr (c, 0, i)` and
`x_i = inr (c, 1, i)`. Its non-edges are the orthogonality constraints (`PSDPowered.gCons`):
the three triples are orthonormal, `a_i ⊥ b_i`, `b_i ⊥ x_i` (two prisms sharing `B`), and
`x_1 ⊥ x_1'` across copies of adjacent vertices of `H` (`x_1` is `inr (c, 1, 0)`). The weight is
one on the palette–copy edges, so the objective of a feasible correction `A` is
`∑_{copy vertices y} ∑_j A(y, a_j)²` (`PSDPowered.gadgetObjective`; forbidden entries vanish).

* `PSDPowered.card_gVert`: the gadget has `3 + 6|C|` vertices, so `T = 6|C| = |V(G)| - 3`.
* `PSDPowered.gadgetObjective_le`: the objective is at most `T` (Bessel at every copy vertex).
* `PSDPowered.gadget_complete`: a proper 3-coloring of `H` gives a feasible correction with
  objective exactly `T` (palette = standard basis, `B` and `X` cyclic shifts).
* `PSDPowered.gadget_overlap_unique`, `PSDPowered.gadget_orth_overlap`: the Bessel steps of the
  soundness argument (a copy vertex has at most one palette overlap `> 1/2`; two orthogonal
  representatives cannot both have overlap `> 1/2` with the same palette vector).

The quantitative two-prism estimate of Appendix A and the reduction from the hardness of
3-coloring (Austrin–O'Donnell–Tan–Wright) are not formalized.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

variable {W : Type*} {C : Type*} [Fintype C] [DecidableEq C]

/-- Vertices of the gadget: palette `inl j`; copy vertices `inr (c, 0, i)` (`b_i`) and
`inr (c, 1, i)` (`x_i`). -/
abbrev GVert (C : Type*) := Fin 3 ⊕ (C × Fin 2 × Fin 3)

/-- The orthogonality constraints (non-edges) of the gadget. -/
def gCons (H : SimpleGraph W) (own : C → W) : GVert C → GVert C → Prop
  | .inl j, .inl j' => j ≠ j'
  | .inl j, .inr (_, s, i) => s = 0 ∧ i = j
  | .inr (_, s, i), .inl j => s = 0 ∧ i = j
  | .inr (c, s, i), .inr (c', s', i') =>
      (c = c' ∧ s = s' ∧ i ≠ i') ∨ (c = c' ∧ s ≠ s' ∧ i = i') ∨
        (s = 1 ∧ s' = 1 ∧ i = 0 ∧ i' = 0 ∧ H.Adj (own c) (own c'))

theorem gCons_symm {H : SimpleGraph W} {own : C → W} {x y : GVert C} (h : gCons H own x y) :
    gCons H own y x := by
  rcases x with j | ⟨c, s, i⟩ <;> rcases y with j' | ⟨c', s', i'⟩ <;> simp only [gCons] at h ⊢
  · exact Ne.symm h
  · exact h
  · exact h
  · rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, h, rfl⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨rfl, rfl, Ne.symm h⟩
    · exact Or.inr (Or.inl ⟨rfl, Ne.symm h, rfl⟩)
    · exact Or.inr (Or.inr ⟨h2, h1, h4, h3, h5.symm⟩)

/-- The gadget graph: distinct vertices without an orthogonality constraint. -/
def gadgetGraph (H : SimpleGraph W) (own : C → W) : SimpleGraph (GVert C) where
  Adj x y := x ≠ y ∧ ¬ gCons H own x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 (gCons_symm h')⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem not_adj_of_gCons {H : SimpleGraph W} {own : C → W} {x y : GVert C}
    (h : gCons H own x y) : ¬ (gadgetGraph H own).Adj x y := fun h' => h'.2 h

/-- The objective: weight one on the palette–copy edges. -/
def gadgetObjective (A : Matrix (GVert C) (GVert C) ℝ) : ℝ :=
  ∑ y : C × Fin 2 × Fin 3, ∑ j : Fin 3, A (.inr y) (.inl j) ^ 2

/-- The gadget has `3 + 6|C|` vertices. -/
theorem card_gVert : Fintype.card (GVert C) = 3 + 6 * Fintype.card C := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-! ## The upper bound -/

/-- Bessel's inequality for a finite orthonormal family and a unit vector. -/
theorem bessel_fin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    {b : Fin k → E} (hb : Orthonormal ℝ b) {u : E} (hu : ⟪u, u⟫_ℝ = 1) :
    ∑ a, ⟪b a, u⟫_ℝ ^ 2 ≤ 1 := by
  have h := resid_inner hb u u
  have h0 := real_inner_self_nonneg (x := u - ∑ a, ⟪b a, u⟫_ℝ • b a)
  rw [h, hu] at h0
  simp only [sq]
  linarith

/-- The Gram data of a feasible correction of the gadget. -/
theorem gadget_gram {H : SimpleGraph W} {own : C → W} {A : Matrix (GVert C) (GVert C) ℝ}
    (hA : Feasible (gadgetGraph H own) A) :
    ∃ w : GVert C → EuclideanSpace ℝ (GVert C), (∀ x, ⟪w x, w x⟫_ℝ = 1) ∧
      (∀ x y, x ≠ y → ⟪w x, w y⟫_ℝ = A x y) ∧
      (∀ x y, x ≠ y → gCons H own x y → ⟪w x, w y⟫_ℝ = 0) := by
  obtain ⟨w, hw⟩ := exists_gram_of_posSemidef hA.2.1
  have hdiag : ∀ x, ⟪w x, w x⟫_ℝ = 1 := by
    intro x
    rw [← hw, Matrix.add_apply, one_apply_eq,
      hA.2.2 x x ((gadgetGraph H own).loopless.irrefl x), add_zero]
  have hoff : ∀ x y, x ≠ y → ⟪w x, w y⟫_ℝ = A x y := by
    intro x y hxy; rw [← hw, Matrix.add_apply, one_apply_ne hxy, zero_add]
  exact ⟨w, hdiag, hoff, fun x y hxy hc => by
    rw [hoff x y hxy]; exact hA.2.2 x y (not_adj_of_gCons hc)⟩

/-- **Theorem 7.3, upper bound.** The objective is at most `T = 6|C|`. -/
theorem gadgetObjective_le {H : SimpleGraph W} {own : C → W}
    {A : Matrix (GVert C) (GVert C) ℝ} (hA : Feasible (gadgetGraph H own) A) :
    gadgetObjective A ≤ 6 * Fintype.card C := by
  obtain ⟨w, hu, hoff, horth⟩ := gadget_gram hA
  have hb : Orthonormal ℝ (fun j : Fin 3 => w (.inl j)) := by
    refine orthonormal_iff_ite.2 fun j j' => ?_
    split_ifs with h
    · subst h; exact hu _
    · exact horth _ _ (fun h' => h (Sum.inl_injective h')) h
  have hrow : ∀ y : C × Fin 2 × Fin 3, ∑ j : Fin 3, A (.inr y) (.inl j) ^ 2 ≤ 1 := by
    intro y
    have := bessel_fin hb (hu (.inr y))
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) this
    rw [← hoff _ _ Sum.inr_ne_inl, real_inner_comm]
  calc gadgetObjective A ≤ ∑ _y : C × Fin 2 × Fin 3, (1 : ℝ) :=
        Finset.sum_le_sum fun y _ => hrow y
    _ = 6 * Fintype.card C := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        push_cast
        ring

/-! ## Soundness steps -/

/-- A copy vertex has at most one palette vector with squared overlap above `1/2`. -/
theorem gadget_overlap_unique {H : SimpleGraph W} {own : C → W}
    {A : Matrix (GVert C) (GVert C) ℝ} (hA : Feasible (gadgetGraph H own) A)
    (y : C × Fin 2 × Fin 3) {j j' : Fin 3} (hj : 1 / 2 < A (.inr y) (.inl j) ^ 2)
    (hj' : 1 / 2 < A (.inr y) (.inl j') ^ 2) : j = j' := by
  by_contra hne
  obtain ⟨w, hu, hoff, horth⟩ := gadget_gram hA
  have hb : Orthonormal ℝ (fun j : Fin 3 => w (.inl j)) := by
    refine orthonormal_iff_ite.2 fun i i' => ?_
    split_ifs with h
    · subst h; exact hu _
    · exact horth _ _ (fun h' => h (Sum.inl_injective h')) h
  have hB := bessel_fin hb (hu (.inr y))
  have hval : ∀ i, ⟪w (.inl i), w (.inr y)⟫_ℝ = A (.inr y) (.inl i) := fun i => by
    rw [real_inner_comm, hoff _ _ Sum.inr_ne_inl]
  simp only [hval] at hB
  have h2 := Finset.sum_le_univ_sum_of_nonneg (s := ({j, j'} : Finset (Fin 3)))
    (f := fun i : Fin 3 => A (.inr y) (.inl i) ^ 2) (fun i => sq_nonneg _)
  rw [Finset.sum_pair hne] at h2
  linarith

/-- Bessel's inequality for two orthonormal vectors. -/
theorem bessel_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v z : E}
    (hu : ⟪u, u⟫_ℝ = 1) (hv : ⟪v, v⟫_ℝ = 1) (huv : ⟪u, v⟫_ℝ = 0) (hz : ⟪z, z⟫_ℝ = 1) :
    ⟪u, z⟫_ℝ ^ 2 + ⟪v, z⟫_ℝ ^ 2 ≤ 1 := by
  have h0 := real_inner_self_nonneg (x := z - ⟪u, z⟫_ℝ • u - ⟪v, z⟫_ℝ • v)
  have hzu : ⟪z, u⟫_ℝ = ⟪u, z⟫_ℝ := real_inner_comm u z
  have hzv : ⟪z, v⟫_ℝ = ⟪v, z⟫_ℝ := real_inner_comm v z
  have hvu : ⟪v, u⟫_ℝ = 0 := (real_inner_comm u v).trans huv
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hu,
    hv, huv, hvu, hz, hzu, hzv] at h0
  nlinarith [h0]

/-- Two orthogonal copy representatives cannot both have squared overlap above `1/2` with the
same palette vector. -/
theorem gadget_orth_overlap {H : SimpleGraph W} {own : C → W}
    {A : Matrix (GVert C) (GVert C) ℝ} (hA : Feasible (gadgetGraph H own) A)
    {y y' : C × Fin 2 × Fin 3} (hyy : y ≠ y')
    (hc : gCons H own (.inr y) (.inr y')) (j : Fin 3) :
    A (.inr y) (.inl j) ^ 2 + A (.inr y') (.inl j) ^ 2 ≤ 1 := by
  obtain ⟨w, hu, hoff, horth⟩ := gadget_gram hA
  have hne : (Sum.inr y : GVert C) ≠ .inr y' := fun h => hyy (Sum.inr_injective h)
  have h1 : ⟪w (.inr y), w (.inl j)⟫_ℝ = A (.inr y) (.inl j) := hoff _ _ Sum.inr_ne_inl
  have h2 : ⟪w (.inr y'), w (.inl j)⟫_ℝ = A (.inr y') (.inl j) := hoff _ _ Sum.inr_ne_inl
  have hB := bessel_two (hu (.inr y)) (hu (.inr y')) (horth _ _ hne hc) (hu (.inl j))
  rw [h1, h2] at hB
  exact hB

/-! ## Completeness -/

/-- The shift of `B` relative to the palette, for a copy of color `col`. -/
def gShiftB (col : Fin 3) : Fin 3 := if col = 1 then 2 else 1

/-- The shift of `X` relative to `B`; the two shifts add up to the color. -/
def gShiftX (col : Fin 3) : Fin 3 := col - gShiftB col

/-- The basis index of the copy vertex `(s, i)` of a copy of color `col`. -/
def gIdxC (col : Fin 3) (s : Fin 2) (i : Fin 3) : Fin 3 :=
  i + gShiftB col + (if s = 0 then 0 else gShiftX col)

/-- The basis index of each gadget vertex in the coloring realization. -/
def gIdx (own : C → W) (κ : W → Fin 3) : GVert C → Fin 3
  | .inl j => j
  | .inr (c, s, i) => gIdxC (κ (own c)) s i

theorem gIdxC_ne_pal : ∀ col i : Fin 3, gIdxC col 0 i ≠ i := by decide

theorem gIdxC_ne_tri : ∀ (col : Fin 3) (s : Fin 2) (i i' : Fin 3), i ≠ i' →
    gIdxC col s i ≠ gIdxC col s i' := by decide

theorem gIdxC_ne_prism : ∀ (col : Fin 3) (s s' : Fin 2) (i : Fin 3), s ≠ s' →
    gIdxC col s i ≠ gIdxC col s' i := by decide

theorem gIdxC_ne_col : ∀ col col' : Fin 3, col ≠ col' → gIdxC col 1 0 ≠ gIdxC col' 1 0 := by
  decide

theorem gIdx_ne {H : SimpleGraph W} {own : C → W} {κ : W → Fin 3}
    (hκ : ∀ u v, H.Adj u v → κ u ≠ κ v) {x y : GVert C} (hc : gCons H own x y) :
    gIdx own κ x ≠ gIdx own κ y := by
  rcases x with j | ⟨c, s, i⟩ <;> rcases y with j' | ⟨c', s', i'⟩ <;> simp only [gCons] at hc
  · exact hc
  · obtain ⟨h1, h2⟩ := hc
    show j ≠ gIdxC _ s' i'
    rw [h1, h2]
    exact (gIdxC_ne_pal _ _).symm
  · obtain ⟨h1, h2⟩ := hc
    show gIdxC _ s i ≠ j'
    rw [h1, h2]
    exact gIdxC_ne_pal _ _
  · show gIdxC _ s i ≠ gIdxC _ s' i'
    rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
    · rw [← h1, ← h2]; exact gIdxC_ne_tri _ _ _ _ h3
    · rw [← h1, ← h3]; exact gIdxC_ne_prism _ _ _ _ h2
    · rw [h1, h2, h3, h4]; exact gIdxC_ne_col _ _ (hκ _ _ h5)

/-- **Theorem 7.3, completeness.** A proper 3-coloring of `H` gives a feasible correction of
the gadget with objective exactly `T = 6|C|`. -/
theorem gadget_complete (H : SimpleGraph W) (own : C → W) (κ : W → Fin 3)
    (hκ : ∀ u v, H.Adj u v → κ u ≠ κ v) :
    ∃ A, Feasible (gadgetGraph H own) A ∧ gadgetObjective A = 6 * Fintype.card C := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j => EuclideanSpace.single j 1
  have he : ∀ j j', ⟪e j, e j'⟫_ℝ = if j = j' then 1 else 0 := by
    intro j j'
    simp only [e, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]
    split_ifs with h1 h2 h2 <;> simp_all
  let w : GVert C → EuclideanSpace ℝ (Fin 3) := fun x => e (gIdx own κ x)
  have hu : ∀ x, ⟪w x, w x⟫_ℝ = 1 := fun x => by simp only [w]; rw [he, if_pos rfl]
  have horth : ∀ x y, x ≠ y → ¬ (gadgetGraph H own).Adj x y → ⟪w x, w y⟫_ℝ = 0 := by
    intro x y hxy hn
    have hc : gCons H own x y := by
      by_contra hc'
      exact hn ⟨hxy, hc'⟩
    simp only [w, he, if_neg (gIdx_ne hκ hc)]
  refine ⟨corr w, feasible_corr _ hu horth, ?_⟩
  unfold gadgetObjective
  have hrow : ∀ y : C × Fin 2 × Fin 3, ∑ j : Fin 3, corr w (.inr y) (.inl j) ^ 2 = 1 := by
    intro y
    simp only [corr, if_neg (Sum.inr_ne_inl), w, he, gIdx]
    simp
  rw [Finset.sum_congr rfl fun y _ => hrow y]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- **The gadget identity.** For a 3-colorable `H` the maximum of the objective over feasible
corrections is attained and equals `T = |V(G)| - 3`. -/
theorem gadget_identity (H : SimpleGraph W) (own : C → W) (κ : W → Fin 3)
    (hκ : ∀ u v, H.Adj u v → κ u ≠ κ v) :
    IsGreatest (gadgetObjective '' {A | Feasible (gadgetGraph H own) A})
      ((Fintype.card (GVert C) : ℝ) - 3) := by
  have hT : ((Fintype.card (GVert C) : ℝ) - 3) = 6 * Fintype.card C := by
    rw [card_gVert]; push_cast; ring
  rw [hT]
  obtain ⟨A, hA, hobj⟩ := gadget_complete H own κ hκ
  exact ⟨⟨A, hA, hobj⟩, by rintro _ ⟨B, hB, rfl⟩; exact gadgetObjective_le hB⟩

end PSDPowered
