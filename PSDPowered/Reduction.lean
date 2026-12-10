/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.Basic

/-!
# The orthogonality-dimension reduction (Paper III, Theorem 7.2, combinatorial part)

Given a graph `H` on `V` and `k`, the graph `G = reductionGraph H k` on `V ⊕ Fin k` is the
complement of `H` on the original vertices plus `k` pairwise nonadjacent anchors adjacent to
every original vertex. The weight is one on the anchor edges and zero elsewhere, so the
quadratic objective of a feasible correction `A` is `∑ᵢ ∑ₐ A(i, a)²` (`reductionObjective`).

* `PSDPowered.reductionObjective_le`: the objective is at most `n = |V|` (Bessel).
* `PSDPowered.reduction_attained_iff`: the value `n` is attained iff `H` has a real
  orthogonal representation in `ℝ^k` (nonzero vectors, adjacent vertices orthogonal).

The NP-hardness consequence (Peeters' theorem for `k = 3`) is a statement about Turing
machines and is not formalized.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The reduction graph: complement of `H` on `V`, plus `k` independent anchors joined to all
of `V`. -/
def reductionGraph (H : SimpleGraph V) (k : ℕ) : SimpleGraph (V ⊕ Fin k) :=
  SimpleGraph.fromRel fun x y =>
    Sum.elim (fun i => Sum.elim (fun j => ¬ H.Adj i j) (fun _ => True) y)
      (fun _ => Sum.elim (fun _ => True) (fun _ => False) y) x

theorem reductionGraph_adj_inl_inl {H : SimpleGraph V} {k : ℕ} {i j : V} :
    (reductionGraph H k).Adj (.inl i) (.inl j) ↔ i ≠ j ∧ ¬ H.Adj i j := by
  simp only [reductionGraph, SimpleGraph.fromRel_adj, Sum.elim_inl, ne_eq, Sum.inl.injEq]
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact ⟨h, h'⟩
    · exact ⟨h, fun h'' => h' h''.symm⟩
  · rintro ⟨h, h'⟩; exact ⟨h, Or.inl h'⟩

theorem reductionGraph_adj_inl_inr {H : SimpleGraph V} {k : ℕ} {i : V} {a : Fin k} :
    (reductionGraph H k).Adj (.inl i) (.inr a) := by
  simp [reductionGraph]

theorem reductionGraph_not_adj_inr_inr {H : SimpleGraph V} {k : ℕ} {a b : Fin k} :
    ¬ (reductionGraph H k).Adj (.inr a) (.inr b) := by
  simp [reductionGraph]

/-- The objective `∑_e w_e A_e²` with weight one on anchor edges and zero elsewhere. -/
def reductionObjective {k : ℕ} (A : Matrix (V ⊕ Fin k) (V ⊕ Fin k) ℝ) : ℝ :=
  ∑ i, ∑ a, A (.inl i) (.inr a) ^ 2

/-- Residual of a vector after projecting onto an orthonormal family. -/
theorem resid_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    {b : Fin k → E} (hb : Orthonormal ℝ b) (u v : E) :
    ⟪u - ∑ a, ⟪b a, u⟫_ℝ • b a, v - ∑ a, ⟪b a, v⟫_ℝ • b a⟫_ℝ =
      ⟪u, v⟫_ℝ - ∑ a, ⟪b a, u⟫_ℝ * ⟪b a, v⟫_ℝ := by
  have h1 : ⟪u, ∑ a, ⟪b a, v⟫_ℝ • b a⟫_ℝ = ∑ a, ⟪b a, u⟫_ℝ * ⟪b a, v⟫_ℝ := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_smul_right, real_inner_comm u (b a)]; ring
  have h2 : ⟪∑ a, ⟪b a, u⟫_ℝ • b a, v⟫_ℝ = ∑ a, ⟪b a, u⟫_ℝ * ⟪b a, v⟫_ℝ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_smul_left]
  have h3 : ⟪∑ a, ⟪b a, u⟫_ℝ • b a, ∑ a, ⟪b a, v⟫_ℝ • b a⟫_ℝ =
      ∑ a, ⟪b a, u⟫_ℝ * ⟪b a, v⟫_ℝ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_smul_left, hb.inner_right_fintype]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h3, h2, h1]
  ring

/-- The Gram data of a feasible correction of the reduction graph. -/
theorem reduction_gram {H : SimpleGraph V} {k : ℕ} {A : Matrix (V ⊕ Fin k) (V ⊕ Fin k) ℝ}
    (hA : Feasible (reductionGraph H k) A) :
    ∃ w : V ⊕ Fin k → EuclideanSpace ℝ (V ⊕ Fin k),
      Orthonormal ℝ (fun a => w (.inr a)) ∧ (∀ i, ⟪w (.inl i), w (.inl i)⟫_ℝ = 1) ∧
      (∀ i a, ⟪w (.inr a), w (.inl i)⟫_ℝ = A (.inl i) (.inr a)) ∧
      (∀ i j, i ≠ j → ⟪w (.inl i), w (.inl j)⟫_ℝ = A (.inl i) (.inl j)) := by
  obtain ⟨w, hw⟩ := exists_gram_of_posSemidef hA.2.1
  have hdiag : ∀ x, ⟪w x, w x⟫_ℝ = 1 := by
    intro x
    rw [← hw, Matrix.add_apply, one_apply_eq,
      hA.2.2 x x ((reductionGraph H k).loopless.irrefl x), add_zero]
  have hoff : ∀ x y, x ≠ y → ⟪w x, w y⟫_ℝ = A x y := by
    intro x y hxy; rw [← hw, Matrix.add_apply, one_apply_ne hxy, zero_add]
  have hsym : ∀ x y, A x y = A y x := fun x y => by simpa using (hA.1.apply x y).symm
  refine ⟨w, orthonormal_iff_ite.2 fun a b => ?_, fun i => hdiag _, fun i a => ?_,
    fun i j hij => hoff _ _ (fun h => hij (Sum.inl_injective h))⟩
  · split_ifs with h
    · subst h; exact hdiag _
    · rw [hoff _ _ (fun h' => h (Sum.inr_injective h'))]
      exact hA.2.2 _ _ reductionGraph_not_adj_inr_inr
  · rw [hoff _ _ Sum.inr_ne_inl, hsym]

/-- **Theorem 7.2, bound.** The objective is at most `n` on every feasible correction. -/
theorem reductionObjective_le (H : SimpleGraph V) (k : ℕ)
    {A : Matrix (V ⊕ Fin k) (V ⊕ Fin k) ℝ} (hA : Feasible (reductionGraph H k) A) :
    reductionObjective A ≤ Fintype.card V := by
  obtain ⟨w, hb, hu, hc, -⟩ := reduction_gram hA
  have hrow : ∀ i, ∑ a, A (.inl i) (.inr a) ^ 2 ≤ 1 := by
    intro i
    have h := resid_inner hb (w (.inl i)) (w (.inl i))
    have h0 := real_inner_self_nonneg (x := w (.inl i) - ∑ a, ⟪w (.inr a), w (.inl i)⟫_ℝ •
      w (.inr a))
    simp only [hc, hu] at h h0
    simp only [sq]
    linarith
  calc reductionObjective A ≤ ∑ _i : V, (1 : ℝ) := Finset.sum_le_sum fun i _ => hrow i
    _ = Fintype.card V := by simp

/-- **Theorem 7.2, characterization.** The bound `n` is attained iff `H` admits a real
orthogonal representation in `ℝ^k`: nonzero vectors with adjacent vertices orthogonal. -/
theorem reduction_attained_iff (H : SimpleGraph V) (k : ℕ) :
    (∃ A, Feasible (reductionGraph H k) A ∧ reductionObjective A = Fintype.card V) ↔
      ∃ f : V → Fin k → ℝ, (∀ i, f i ≠ 0) ∧ ∀ i j, H.Adj i j → ∑ a, f i a * f j a = 0 := by
  constructor
  · rintro ⟨A, hA, hobj⟩
    obtain ⟨w, hb, hu, hc, hoff⟩ := reduction_gram hA
    have hres : ∀ i, ⟪w (.inl i) - ∑ a, ⟪w (.inr a), w (.inl i)⟫_ℝ • w (.inr a),
        w (.inl i) - ∑ a, ⟪w (.inr a), w (.inl i)⟫_ℝ • w (.inr a)⟫_ℝ =
          1 - ∑ a, A (.inl i) (.inr a) ^ 2 := by
      intro i
      rw [resid_inner hb, hu]
      simp only [hc, sq]
    have hnn : ∀ i, 0 ≤ 1 - ∑ a, A (.inl i) (.inr a) ^ 2 := fun i =>
      hres i ▸ real_inner_self_nonneg
    have hsum : ∑ i, (1 - ∑ a, A (.inl i) (.inr a) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [← reductionObjective, hobj, sub_self]
    have hrow : ∀ i, ∑ a, A (.inl i) (.inr a) ^ 2 = 1 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 hsum i (Finset.mem_univ _)
      linarith
    have hzero : ∀ i, w (.inl i) - ∑ a, ⟪w (.inr a), w (.inl i)⟫_ℝ • w (.inr a) = 0 := by
      intro i
      rw [← inner_self_eq_zero (𝕜 := ℝ), hres i, hrow i, sub_self]
    refine ⟨fun i a => A (.inl i) (.inr a), fun i hf => ?_, fun i j hij => ?_⟩
    · have := hrow i
      simp only [show ∀ a, A (.inl i) (.inr a) = 0 from fun a => congrFun hf a] at this
      simp at this
    · have hij' : i ≠ j := H.ne_of_adj hij
      have hA0 : A (.inl i) (.inl j) = 0 :=
        hA.2.2 _ _ (fun h => (reductionGraph_adj_inl_inl.1 h).2 hij)
      have h := resid_inner hb (w (.inl i)) (w (.inl j))
      rw [hzero i, hzero j, inner_zero_left, hoff i j hij', hA0] at h
      simp only [hc] at h
      linarith
  · rintro ⟨f, hf0, horth⟩
    set N : V → ℝ := fun i => ∑ a, f i a ^ 2 with hN
    have hNpos : ∀ i, 0 < N i := by
      intro i
      obtain ⟨a, ha⟩ := Function.ne_iff.1 (hf0 i)
      have h1 : 0 < f i a ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ha))
      exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun a => f i a ^ 2)
        (fun a _ => sq_nonneg _) (Finset.mem_univ a))
    set g : V → Fin k → ℝ := fun i a => f i a / Real.sqrt (N i) with hg
    have hsq : ∀ i, Real.sqrt (N i) ^ 2 = N i := fun i => Real.sq_sqrt (hNpos i).le
    have hsqpos : ∀ i, 0 < Real.sqrt (N i) := fun i => Real.sqrt_pos.2 (hNpos i)
    have hgunit : ∀ i, ∑ a, g i a * g i a = 1 := by
      intro i
      have e : ∑ a, g i a * g i a = (∑ a, f i a ^ 2) / Real.sqrt (N i) ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [hg]; ring
      rw [e, hsq i]
      exact div_self (hNpos i).ne'
    have hgorth : ∀ i j, H.Adj i j → ∑ a, g i a * g j a = 0 := by
      intro i j hij
      have e : ∑ a, g i a * g j a =
          (∑ a, f i a * f j a) / (Real.sqrt (N i) * Real.sqrt (N j)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [hg]; ring
      rw [e, horth i j hij, zero_div]
    let B : Matrix (V ⊕ Fin k) (Fin k) ℝ :=
      Sum.elim (fun i a => g i a) (fun b a => if b = a then (1 : ℝ) else 0)
    set M := B * Bᴴ with hMdef
    have hM : ∀ x y, M x y = ∑ c, B x c * B y c := by
      intro x y; simp [hMdef, Matrix.mul_apply, conjTranspose_apply]
    have hMpsd : M.PosSemidef := posSemidef_self_mul_conjTranspose B
    refine ⟨M - 1, ⟨hMpsd.1.sub isHermitian_one, by rwa [add_sub_cancel], ?_⟩, ?_⟩
    · rintro (i | a) (j | b) hadj
      · by_cases hij : i = j
        · subst hij
          rw [Matrix.sub_apply, hM, one_apply_eq]
          simp only [B, Sum.elim_inl]
          rw [hgunit, sub_self]
        · have hH : H.Adj i j := by
            by_contra h; exact hadj (reductionGraph_adj_inl_inl.2 ⟨hij, h⟩)
          rw [Matrix.sub_apply, hM, one_apply_ne (fun h => hij (Sum.inl_injective h))]
          simp only [B, Sum.elim_inl]
          rw [hgorth i j hH, sub_zero]
      · exact absurd reductionGraph_adj_inl_inr hadj
      · exact absurd reductionGraph_adj_inl_inr.symm hadj
      · rw [Matrix.sub_apply, hM]
        simp only [B, Sum.elim_inr, mul_ite, mul_one, mul_zero]
        by_cases hab : a = b
        · subst hab; simp
        · rw [one_apply_ne (fun h => hab (Sum.inr_injective h))]
          simp [hab]
    · have hentry : ∀ i a, (M - 1) (.inl i) (.inr a) = g i a := by
        intro i a
        rw [Matrix.sub_apply, hM, one_apply_ne Sum.inl_ne_inr]
        simp [B]
      simp only [reductionObjective, hentry, sq, hgunit]
      simp
end PSDPowered
