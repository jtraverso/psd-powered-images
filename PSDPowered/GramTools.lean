/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.Basic

/-!
# Gram-vector tools for powered images

* `PSDPowered.corr`: the correction matrix of a family of unit vectors (off-diagonal Gram
  entries, zero diagonal).
* `PSDPowered.feasible_corr`: it is feasible when non-adjacent vectors are orthogonal.
* `PSDPowered.mem_powerImage_of_unit`: the resulting powered vector lies in `Q_r(G)`.
* `PSDPowered.exists_unit_gram`: every feasible correction is the correction matrix of unit
  vectors of `ℝ^V`.
* `PSDPowered.entry_eq_zero_of_coord`: a zero powered coordinate forces a zero entry.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The correction matrix of a family of vectors: off-diagonal Gram entries, zero diagonal. -/
def corr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : V → E) :
    Matrix V V ℝ :=
  fun i j => if i = j then 0 else ⟪w i, w j⟫_ℝ

theorem one_add_corr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w : V → E}
    (hw : ∀ i, ⟪w i, w i⟫_ℝ = 1) : (1 : Matrix V V ℝ) + corr w = gram w := by
  ext i j
  by_cases h : i = j
  · subst h; simp only [corr, gram, Matrix.add_apply, one_apply_eq, hw, ite_true]; norm_num
  · simp [corr, gram, h, one_apply_ne h]

/-- Unit vectors with non-adjacent pairs orthogonal give a feasible correction. -/
theorem feasible_corr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : SimpleGraph V) {w : V → E} (hw : ∀ i, ⟪w i, w i⟫_ℝ = 1)
    (horth : ∀ i j, i ≠ j → ¬ G.Adj i j → ⟪w i, w j⟫_ℝ = 0) : Feasible G (corr w) := by
  refine ⟨IsHermitian.ext fun i j => ?_, ?_, fun i j h => ?_⟩
  · by_cases h : i = j
    · subst h; simp [corr]
    · simp [corr, h, Ne.symm h, real_inner_comm]
  · rw [one_add_corr hw]; exact gram_posSemidef w
  · by_cases hij : i = j
    · simp [corr, hij]
    · simp [corr, hij, horth i j hij h]

/-- The powered vector of a family of unit vectors (non-adjacent pairs orthogonal). -/
theorem mem_powerImage_of_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : SimpleGraph V) (r : ℝ) {w : V → E} (hw : ∀ i, ⟪w i, w i⟫_ℝ = 1)
    (horth : ∀ i j, i ≠ j → ¬ G.Adj i j → ⟪w i, w j⟫_ℝ = 0) {x : G.edgeSet → ℝ}
    (hx : ∀ i j (h : G.Adj i j), x ⟨s(i, j), G.mem_edgeSet.2 h⟩ = |⟪w i, w j⟫_ℝ| ^ r) :
    x ∈ powerImage G r := by
  refine ⟨corr w, feasible_corr G hw horth, fun i j h => ?_⟩
  rw [hx i j h]
  simp [corr, G.ne_of_adj h]

/-- Every feasible correction is the correction matrix of unit vectors in `ℝ^V`. -/
theorem exists_unit_gram {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : Feasible G A) :
    ∃ w : V → EuclideanSpace ℝ V, (∀ i, ⟪w i, w i⟫_ℝ = 1) ∧
      ∀ i j, i ≠ j → ⟪w i, w j⟫_ℝ = A i j := by
  obtain ⟨w, hw⟩ := exists_gram_of_posSemidef hA.2.1
  refine ⟨w, fun i => ?_, fun i j h => ?_⟩
  · rw [← hw, Matrix.add_apply, one_apply_eq, hA.2.2 i i (G.loopless.irrefl i), add_zero]
  · rw [← hw, Matrix.add_apply, one_apply_ne h, zero_add]

/-- A zero powered coordinate forces a zero entry. -/
theorem entry_eq_zero_of_coord {G : SimpleGraph V} {r : ℝ} (hr : 0 < r) {A : Matrix V V ℝ}
    {x : G.edgeSet → ℝ} (hx : ∀ i j (h : G.Adj i j), x ⟨s(i, j), G.mem_edgeSet.2 h⟩ = |A i j| ^ r)
    {i j : V} (h : G.Adj i j) (h0 : x ⟨s(i, j), G.mem_edgeSet.2 h⟩ = 0) : A i j = 0 := by
  rw [hx i j h] at h0
  exact abs_eq_zero.1 ((Real.rpow_eq_zero (abs_nonneg _) hr.ne').1 h0)

/-- An entry vanishes when the pair is not an edge or its coordinate is zero. -/
theorem entry_eq_zero {G : SimpleGraph V} {r : ℝ} (hr : 0 < r) {A : Matrix V V ℝ}
    (hA : Feasible G A)
    {x : G.edgeSet → ℝ} (hx : ∀ i j (h : G.Adj i j), x ⟨s(i, j), G.mem_edgeSet.2 h⟩ = |A i j| ^ r)
    {i j : V} (h0 : ∀ h : G.Adj i j, x ⟨s(i, j), G.mem_edgeSet.2 h⟩ = 0) : A i j = 0 := by
  by_cases h : G.Adj i j
  · exact entry_eq_zero_of_coord hr hx h (h0 h)
  · exact hA.2.2 i j h

/-- The zero correction is feasible. -/
theorem feasible_zero (G : SimpleGraph V) : Feasible G 0 :=
  ⟨isHermitian_zero, by simpa using PosSemidef.one, fun _ _ _ => rfl⟩

/-- Two Sym2 pairs differ when the unordered pairs of endpoints differ. -/
theorem sym2_ne {a b c d : V} (h1 : ¬ (a = c ∧ b = d)) (h2 : ¬ (a = d ∧ b = c)) :
    s(a, b) ≠ s(c, d) := by
  rw [Ne, Sym2.eq_iff]; tauto

end PSDPowered
