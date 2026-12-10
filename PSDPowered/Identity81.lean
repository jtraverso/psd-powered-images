/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.Theorem61Suff

/-!
# The identity (8.1) of Paper III

For every `r > 0` and every tree-like list `l` of vertex sets covering all vertices and all
edges of `G` (e.g. the blocks of `G`), the powered image is exactly
`Q_r(G) = {x : x_ij = (d_iB d_jB)^{r/2} z^B_ij, z^B ∈ Q_r(G[B]), d_iB ≥ 0, ∑_{B ∋ i} d_iB = 1}`
where `B` is the member containing the edge `ij` (`PSDPowered.splitImage`,
`PSDPowered.identity_8_1`). Here `Q_r(G[B])` is `PSDPowered.localImage G r B`, the powered image
of `G[B]` extended by zero.

Forward inclusion: Lemma 5.1 (`PSDPowered.split_feasible`); the remainder diagonal of the
splitting is absorbed into one member containing each vertex, and each local Gram family is
rescaled by `d^{-1/2}` (norms at most one, completed by the diagonal). Reverse inclusion: the
local unit Gram vectors, multiplied by `√d_iB`, are summed over the members.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The right-hand side of (8.1). -/
def splitImage (G : SimpleGraph V) (r : ℝ) (l : List (Finset V)) : Set (G.edgeSet → ℝ) :=
  {x | ∃ (d : Fin l.length → V → ℝ) (z : Fin l.length → G.edgeSet → ℝ),
    (∀ (k : Fin l.length) i, 0 ≤ d k i) ∧
    (∀ i, ∑ k ∈ Finset.univ.filter (fun k : Fin l.length => i ∈ blk l k), d k i = 1) ∧
    (∀ (k : Fin l.length), z k ∈ localImage G r (blk l k)) ∧
    ∀ (k : Fin l.length) (i j : V) (h : G.Adj i j), i ∈ blk l k → j ∈ blk l k →
      x (eIdx G h) = (d k i * d k j) ^ (r / 2) * z k (eIdx G h)}

/-- `(s²)^{r/2} = s^r` for `s ≥ 0`. -/
theorem sq_rpow_half {s r : ℝ} (hs : 0 ≤ s) : (s ^ 2) ^ (r / 2) = s ^ r := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
  congr 1
  push_cast
  ring

theorem rescale_rpow {r a b X : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    (a * b) ^ (r / 2) * |(√a)⁻¹ * (√b)⁻¹ * X| ^ r = |X| ^ r := by
  set s := √a * √b with hs
  have hs0 : 0 < s := mul_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb)
  have hss : a * b = s ^ 2 := by
    rw [hs, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  rw [hss, sq_rpow_half hs0.le, ← mul_inv, ← hs, abs_mul, abs_of_pos (inv_pos.2 hs0),
    Real.mul_rpow (inv_pos.2 hs0).le (abs_nonneg _), ← mul_assoc,
    ← Real.mul_rpow hs0.le (inv_pos.2 hs0).le, mul_inv_cancel₀ hs0.ne', Real.one_rpow, one_mul]

/-- **(8.1), forward inclusion.** -/
theorem powerImage_subset_splitImage (G : SimpleGraph V) {r : ℝ} (hr : 0 < r)
    (l : List (Finset V)) (hl : TreeLike l)
    (hcov : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B) (hcovV : ∀ i, ∃ B ∈ l, i ∈ B) :
    powerImage G r ⊆ splitImage G r l := by
  classical
  rintro x ⟨A, hA, hx⟩
  obtain ⟨D, a, ha, hmass, hsingle⟩ := split_feasible G l hl hcov hA
  have hk0 : ∀ i, ∃ k : Fin l.length, i ∈ blk l k := by
    intro i
    obtain ⟨B, hB, hiB⟩ := hcovV i
    obtain ⟨k, hk, rfl⟩ := exists_blk_of_mem hB
    exact ⟨⟨k, hk⟩, hiB⟩
  choose k0 hk0 using hk0
  set d : Fin l.length → V → ℝ := fun k i =>
    mass a k i + if k = k0 i then ⟪D i, D i⟫_ℝ else 0 with hd
  have hd0 : ∀ (k : Fin l.length) i, 0 ≤ d k i := fun k i => by
    simp only [hd]
    have := mass_nonneg a k i
    split_ifs
    · linarith [real_inner_self_nonneg (x := D i)]
    · linarith
  have hmd : ∀ (k : Fin l.length) i, mass a k i ≤ d k i := fun k i => by
    simp only [hd]
    split_ifs
    · linarith [real_inner_self_nonneg (x := D i)]
    · linarith
  have hdout : ∀ (k : Fin l.length) i, i ∉ blk l k → d k i = 0 := by
    intro k i hi
    simp only [hd, mass, ha k i hi, inner_zero_left, zero_add]
    rw [if_neg]
    rintro rfl
    exact hi (hk0 i)
  have hsum : ∀ i, ∑ k ∈ Finset.univ.filter (fun k : Fin l.length => i ∈ blk l k), d k i = 1 := by
    intro i
    rw [Finset.sum_filter]
    have : ∀ k : Fin l.length, (if i ∈ blk l k then d k i else 0) = d k i := fun k => by
      split_ifs with h
      · rfl
      · exact (hdout k i h).symm
    rw [Finset.sum_congr rfl fun k _ => this k]
    simp only [hd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    linarith [hmass i]
  -- rescaled local vectors
  set u : Fin l.length → V → Vec V := fun k i =>
    if 0 < d k i then (√(d k i))⁻¹ • a k i else 0 with hu
  have hu1 : ∀ (k : Fin l.length) i, ⟪u k i, u k i⟫_ℝ ≤ 1 := by
    intro k i
    simp only [hu]
    split_ifs with h
    · rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt h.le]
      have := hmd k i
      rw [mass] at this
      rw [inv_mul_le_iff₀ h]
      linarith
    · simp
  set T : Fin l.length → Matrix V V ℝ := fun k i j =>
    if i = j then 0 else ⟪u k i, u k j⟫_ℝ with hT
  have huz : ∀ (k : Fin l.length) i, i ∉ blk l k → u k i = 0 := by
    intro k i hi
    simp only [hu, ha k i hi, smul_zero, ite_self]
  have huv : ∀ (k : Fin l.length) i j, ⟪u k i, u k j⟫_ℝ =
      (if 0 < d k i ∧ 0 < d k j then (√(d k i))⁻¹ * (√(d k j))⁻¹ * ⟪a k i, a k j⟫_ℝ else 0) := by
    intro k i j
    simp only [hu]
    by_cases hi : 0 < d k i <;> by_cases hj : 0 < d k j
    · rw [if_pos hi, if_pos hj, if_pos ⟨hi, hj⟩, real_inner_smul_left, real_inner_smul_right]
      ring
    · rw [if_pos hi, if_neg hj, if_neg (not_and_of_not_right _ hj), inner_zero_right]
    · rw [if_neg hi, if_neg (not_and_of_not_left _ hi), inner_zero_left]
    · rw [if_neg hi, if_neg (not_and_of_not_left _ hi), inner_zero_left]
  have hTfeas : ∀ (k : Fin l.length), Feasible G (T k) := by
    intro k
    refine ⟨IsHermitian.ext fun i j => ?_, ?_, fun i j hnadj => ?_⟩
    · simp only [hT, star_trivial]
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h, real_inner_comm]
    · have : (1 : Matrix V V ℝ) + T k =
          gram (u k) + diagonal (fun i => 1 - ⟪u k i, u k i⟫_ℝ) := by
        ext i j
        rw [Matrix.add_apply, Matrix.add_apply]
        by_cases h : i = j
        · subst h; simp [hT, gram]
        · rw [one_apply_ne h, diagonal_apply_ne _ h]
          simp [hT, gram, h]
      rw [this]
      exact posSemidef_add_diagonal (gram_posSemidef _) (fun i => by linarith [hu1 k i])
    · simp only [hT]
      split_ifs with h
      · rfl
      · by_cases hi : i ∈ blk l k
        · by_cases hj : j ∈ blk l k
          · rw [huv, ← hsingle k i j h hi hj, hA.2.2 i j hnadj]
            simp
          · rw [huz k j hj, inner_zero_right]
        · rw [huz k i hi, inner_zero_left]
  refine ⟨d, fun k => powVec G r (T k), hd0, hsum, fun k => ?_, ?_⟩
  · refine ⟨T k, hTfeas k, fun i j hij => ?_, fun i j h =>
      powVec_apply G r (symm_of_isHermitian (hTfeas k).1) i j h⟩
    simp only [hT] at hij
    split_ifs at hij with h
    · exact absurd rfl hij
    · refine ⟨by_contra fun hi => hij ?_, by_contra fun hj => hij ?_⟩
      · rw [huz k i hi, inner_zero_left]
      · rw [huz k j hj, inner_zero_right]
  · intro k i j h hi hj
    have hij : i ≠ j := G.ne_of_adj h
    show x ⟨s(i, j), G.mem_edgeSet.2 h⟩ =
      (d k i * d k j) ^ (r / 2) * powVec G r (T k) ⟨s(i, j), G.mem_edgeSet.2 h⟩
    rw [hx i j h, powVec_apply G r (symm_of_isHermitian (hTfeas k).1) i j h]
    simp only [hT, if_neg hij, huv, hsingle k i j hij hi hj]
    by_cases hdi : 0 < d k i
    · by_cases hdj : 0 < d k j
      · rw [if_pos ⟨hdi, hdj⟩, rescale_rpow hr hdi hdj]
      · have h0 : d k j = 0 := le_antisymm (not_lt.1 hdj) (hd0 k j)
        have hm : mass a k j = 0 := le_antisymm (h0 ▸ hmd k j) (mass_nonneg a k j)
        have haj : a k j = 0 := inner_self_eq_zero.1 hm
        simp [haj, Real.zero_rpow hr.ne']
    · have h0 : d k i = 0 := le_antisymm (not_lt.1 hdi) (hd0 k i)
      have hm : mass a k i = 0 := le_antisymm (h0 ▸ hmd k i) (mass_nonneg a k i)
      have hai : a k i = 0 := inner_self_eq_zero.1 hm
      simp [hai, Real.zero_rpow hr.ne']

/-- **(8.1), reverse inclusion.** -/
theorem splitImage_subset_powerImage (G : SimpleGraph V) {r : ℝ} (hr : 0 < r)
    (l : List (Finset V)) (hl : TreeLike l)
    (hcov : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B) :
    splitImage G r l ⊆ powerImage G r := by
  classical
  rintro x ⟨d, z, hd0, hsum, hz, hx⟩
  have hloc : ∀ k : Fin l.length, ∃ A : Matrix V V ℝ, Feasible G A ∧
      (∀ i j, A i j ≠ 0 → i ∈ blk l k ∧ j ∈ blk l k) ∧
      ∀ i j (h : G.Adj i j), z k ⟨s(i, j), G.mem_edgeSet.2 h⟩ = |A i j| ^ r := fun k => hz k
  choose Ak hAk hsupp hzA using hloc
  have hw : ∀ k : Fin l.length, ∃ w : V → EuclideanSpace ℝ V, (∀ i, ⟪w i, w i⟫_ℝ = 1) ∧
      ∀ i j, i ≠ j → ⟪w i, w j⟫_ℝ = Ak k i j := fun k => exists_unit_gram (hAk k)
  choose w hw1 hwA using hw
  set b : Fin l.length → V → EuclideanSpace ℝ V := fun k i =>
    if i ∈ blk l k then √(d k i) • w k i else 0 with hb
  have hbb : ∀ (k : Fin l.length) i j, ⟪b k i, b k j⟫_ℝ =
      if i ∈ blk l k ∧ j ∈ blk l k then √(d k i) * √(d k j) * ⟪w k i, w k j⟫_ℝ else 0 := by
    intro k i j
    simp only [hb]
    by_cases hi : i ∈ blk l k <;> by_cases hj : j ∈ blk l k
    · rw [if_pos hi, if_pos hj, if_pos ⟨hi, hj⟩, real_inner_smul_left, real_inner_smul_right]
      ring
    · rw [if_pos hi, if_neg hj, if_neg (not_and_of_not_right _ hj), inner_zero_right]
    · rw [if_neg hi, if_neg (not_and_of_not_left _ hi), inner_zero_left]
    · rw [if_neg hi, if_neg (not_and_of_not_left _ hi), inner_zero_left]
  set X : Matrix V V ℝ := ∑ k, gram (b k) with hX
  have hXpsd : X.PosSemidef := Matrix.posSemidef_sum _ fun k _ => gram_posSemidef _
  have hXd : ∀ i, X i i = 1 := by
    intro i
    simp only [hX, Matrix.sum_apply, gram, hbb, and_self]
    rw [← hsum i, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rw [hw1, mul_one, Real.mul_self_sqrt (hd0 k i)]
    · rfl
  have hXo : ∀ i j, i ≠ j → X i j = ∑ k : Fin l.length, if i ∈ blk l k ∧ j ∈ blk l k then
      √(d k i) * √(d k j) * Ak k i j else 0 := by
    intro i j hij
    simp only [hX, Matrix.sum_apply, gram, hbb, hwA _ i j hij]
  refine ⟨X - 1, ⟨?_, by simpa using hXpsd, fun i j hnadj => ?_⟩, fun i j h => ?_⟩
  · exact hXpsd.1.sub (isHermitian_one)
  · rw [Matrix.sub_apply]
    by_cases hij : i = j
    · subst hij; rw [hXd, one_apply_eq, sub_self]
    · rw [hXo i j hij, one_apply_ne hij, sub_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs
      · rw [(hAk k).2.2 i j hnadj, mul_zero]
      · rfl
  · have hij : i ≠ j := G.ne_of_adj h
    rw [Matrix.sub_apply, one_apply_ne hij, sub_zero, hXo i j hij]
    obtain ⟨k, hi, hj, hk⟩ := sum_unique_blk hl hcov h
      (fun k => if i ∈ blk l k ∧ j ∈ blk l k then √(d k i) * √(d k j) * Ak k i j else 0)
      (fun k hk => if_neg hk)
    rw [hk, if_pos ⟨hi, hj⟩]
    have := hx k i j h hi hj
    simp only [eIdx] at this
    rw [this, hzA k i j h, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      Real.mul_rpow (hd0 k i) (hd0 k j), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (hd0 k i), ← Real.rpow_mul (hd0 k j),
      show (1 / 2 : ℝ) * r = r / 2 by ring]

/-- **The identity (8.1).** For `r > 0` and a tree-like list covering every vertex and every edge,
`Q_r(G)` is the set of vectors `x_ij = (d_iB d_jB)^{r/2} z^B_ij` with `z^B ∈ Q_r(G[B])`,
`d ≥ 0` and `∑_{B ∋ i} d_iB = 1`. -/
theorem identity_8_1 (G : SimpleGraph V) {r : ℝ} (hr : 0 < r) (l : List (Finset V))
    (hl : TreeLike l) (hcov : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B)
    (hcovV : ∀ i, ∃ B ∈ l, i ∈ B) :
    powerImage G r = splitImage G r l :=
  Set.Subset.antisymm (powerImage_subset_splitImage G hr l hl hcov hcovV)
    (splitImage_subset_powerImage G hr l hl hcov)

end PSDPowered
