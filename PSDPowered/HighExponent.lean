/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.Basic
public import MatchingPolytope.PSDEdmonds

/-!
# Convexity of the powered image above exponent two (Paper III, Theorem 4.1, last line)

* `PSDPowered.abs_entry_le_one`: entries of a feasible correction have absolute value `≤ 1`.
* `PSDPowered.powerImage_eq_cube`: on a graph of maximum degree at most one, `Q_r(G)` is the
  unit cube (every `r > 0`), §4.4.
* `PSDPowered.not_convex_powerImage_of_two_lt`: a vertex with two neighbours obstructs
  convexity for `r > 2` (the midpoint of two single-edge vectors, via (4.2)).
* `PSDPowered.convex_powerImage_iff_of_two_lt`: **Theorem 4.1, case `r > 2`.**
  `Q_r(G)` is convex iff `Δ(G) ≤ 1`.

The positive semidefiniteness of nonnegative symmetric corrections with row sums at most one is
imported from the Paper II library (`PSDEdmonds.psd_one_add_of_row_sum_le_one`).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Off-diagonal entries of a feasible correction lie in `[-1, 1]`. -/
theorem abs_entry_le_one {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : Feasible G A) (i j : V) :
    |A i j| ≤ 1 := by
  obtain ⟨w, hw⟩ := exists_gram_of_posSemidef hA.2.1
  have hdiag : ∀ k, A k k = 0 := fun k => hA.2.2 k k (G.loopless.irrefl k)
  by_cases hij : i = j
  · subst hij; simp [hdiag]
  have h1 : ∀ k, ‖w k‖ = 1 := by
    intro k
    have := hw k k
    rw [Matrix.add_apply, one_apply_eq, hdiag, add_zero, real_inner_self_eq_norm_sq] at this
    have h0 : 0 ≤ ‖w k‖ := norm_nonneg _
    nlinarith
  have := hw i j
  rw [Matrix.add_apply, one_apply_ne hij, zero_add] at this
  rw [this]
  calc |⟪w i, w j⟫_ℝ| ≤ ‖w i‖ * ‖w j‖ := abs_real_inner_le_norm _ _
    _ = 1 := by rw [h1, h1, one_mul]

theorem powerImage_subset_cube (G : SimpleGraph V) {r : ℝ} (hr : 0 < r) :
    powerImage G r ⊆ {x | ∀ e, 0 ≤ x e ∧ x e ≤ 1} := by
  rintro x ⟨A, hA, hx⟩ ⟨e, he⟩
  induction e using Sym2.ind with
  | _ i j =>
    have hadj := G.mem_edgeSet.1 he
    rw [hx i j hadj]
    exact ⟨Real.rpow_nonneg (abs_nonneg _) _,
      Real.rpow_le_one (abs_nonneg _) (abs_entry_le_one hA i j) hr.le⟩

/-- The value of an edge vector at an ordered pair (zero off the edges). -/
def edgeVal (G : SimpleGraph V) [DecidableRel G.Adj] (x : G.edgeSet → ℝ) (i j : V) : ℝ :=
  if h : G.Adj i j then x ⟨s(i, j), G.mem_edgeSet.2 h⟩ else 0

theorem edgeVal_symm (G : SimpleGraph V) [DecidableRel G.Adj] (x : G.edgeSet → ℝ) (i j : V) :
    edgeVal G x i j = edgeVal G x j i := by
  unfold edgeVal
  by_cases h : G.Adj i j
  · rw [dif_pos h, dif_pos h.symm]
    exact congrArg x (Subtype.ext Sym2.eq_swap)
  · rw [dif_neg h, dif_neg (fun h' => h h'.symm)]

/-- **§4.4.** On a graph of maximum degree at most one, `Q_r(G)` is the unit cube. -/
theorem powerImage_eq_cube (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℝ} (hr : 0 < r)
    (hdeg : ∀ v, G.degree v ≤ 1) :
    powerImage G r = {x | ∀ e, 0 ≤ x e ∧ x e ≤ 1} := by
  apply le_antisymm (powerImage_subset_cube G hr)
  intro x hx
  let A : Matrix V V ℝ := fun i j => edgeVal G x i j ^ (1 / r)
  have hval : ∀ i j (h : G.Adj i j), edgeVal G x i j = x ⟨s(i, j), G.mem_edgeSet.2 h⟩ :=
    fun i j h => by unfold edgeVal; rw [dif_pos h]
  have hnn : ∀ i j, 0 ≤ edgeVal G x i j := by
    intro i j; unfold edgeVal; split_ifs
    · exact (hx _).1
    · exact le_rfl
  have hA0 : ∀ i j, ¬ G.Adj i j → A i j = 0 := by
    intro i j h
    simp only [A, edgeVal, dif_neg h]
    exact Real.zero_rpow (by positivity)
  have hherm : A.IsHermitian :=
    IsHermitian.ext fun i j => by simp only [A, star_trivial, edgeVal_symm G x j i]
  refine ⟨A, ⟨hherm, ?_, hA0⟩, ?_⟩
  · refine PSDEdmonds.psd_one_add_of_row_sum_le_one A hherm
      (fun i j => Real.rpow_nonneg (hnn i j) _) fun i => ?_
    -- at most one neighbour
    have hle : ∀ j, A i j ≤ 1 := fun j =>
      Real.rpow_le_one (hnn i j) (by
        unfold edgeVal; split_ifs
        · exact (hx _).2
        · exact zero_le_one) (by positivity)
    by_cases hex : ∃ j, G.Adj i j
    · obtain ⟨j, hj⟩ := hex
      rw [Finset.sum_eq_single j]
      · exact hle j
      · intro k _ hk
        refine hA0 i k fun hik => hk ?_
        have h2 : ({k, j} : Finset V) ⊆ G.neighborFinset i := by
          intro m hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> simpa
        have h3 : (G.neighborFinset i).card ≤ 1 := by
          rw [G.card_neighborFinset_eq_degree]; exact hdeg i
        have h4 := Finset.card_le_card h2
        by_contra hkj
        rw [Finset.card_pair hkj] at h4
        omega
      · simp
    · push_neg at hex
      rw [Finset.sum_eq_zero fun j _ => hA0 i j (hex j)]
      exact zero_le_one
  · intro i j h
    simp only [A]
    rw [abs_of_nonneg (Real.rpow_nonneg (hnn i j) _), ← Real.rpow_mul (hnn i j),
      one_div_mul_cancel hr.ne', Real.rpow_one, hval i j h]

/-- **§4.4.** For `r > 2`, a vertex with two distinct neighbours makes `Q_r(G)` nonconvex. -/
theorem not_convex_powerImage_of_two_lt (G : SimpleGraph V) {r : ℝ} (hr : 2 < r) {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) : ¬ Convex ℝ (powerImage G r) := by
  classical
  intro hconv
  have hr0 : 0 < r := by linarith
  -- single-edge vectors
  have hsingle : ∀ c, G.Adj v c →
      (fun e : G.edgeSet => if (e : Sym2 V) = s(v, c) then (1 : ℝ) else 0) ∈ powerImage G r := by
    intro c hc
    let A : Matrix V V ℝ := fun i j => if s(i, j) = s(v, c) then 1 else 0
    have hA0 : ∀ i j, ¬ G.Adj i j → A i j = 0 := by
      intro i j h
      simp only [A]
      rw [if_neg]
      intro he
      apply h
      have : s(i, j) ∈ G.edgeSet := he ▸ G.mem_edgeSet.2 hc
      exact G.mem_edgeSet.1 this
    have hherm : A.IsHermitian := IsHermitian.ext fun i j => by
      simp only [A, star_trivial, Sym2.eq_swap]
    refine ⟨A, ⟨hherm, ?_, hA0⟩, ?_⟩
    · refine PSDEdmonds.psd_one_add_of_row_sum_le_one A hherm
        (fun i j => by simp only [A]; split_ifs <;> norm_num) fun i => ?_
      by_cases hi : i = v
      · subst hi
        rw [Finset.sum_eq_single c]
        · simp [A]
        · intro k _ hk
          simp only [A, Sym2.eq_iff]
          rw [if_neg]; rintro (⟨-, h⟩ | ⟨h1, -⟩)
          · exact hk h
          · subst h1; exact G.irrefl hc
        · simp
      · by_cases hic : i = c
        · subst hic
          rw [Finset.sum_eq_single v]
          · simp [A, Sym2.eq_swap]
          · intro k _ hk
            simp only [A, Sym2.eq_iff]
            rw [if_neg]; rintro (⟨h1, -⟩ | ⟨-, h2⟩)
            · subst h1; exact G.irrefl hc
            · exact hk h2
          · simp
        · rw [Finset.sum_eq_zero]
          · exact zero_le_one
          intro k _
          simp only [A, Sym2.eq_iff]
          rw [if_neg]; rintro (⟨h1, -⟩ | ⟨h1, -⟩)
          · exact hi h1
          · exact hic h1
    · intro i j h
      simp only [A]
      split_ifs <;> simp [Real.zero_rpow hr0.ne']
  have hmid := hconv (hsingle a ha) (hsingle b hb) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain ⟨A, hA, hx⟩ := hmid
  have hva := hx v a ha
  have hvb := hx v b hb
  have hsab : s(v, a) ≠ s(v, b) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h2⟩
    · exact hab h
    · subst h2; exact G.irrefl ha
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, if_pos rfl, if_neg hsab,
    if_neg hsab.symm] at hva hvb
  norm_num at hva hvb
  -- the entry `A a b` vanishes
  have hab0 : A a b = 0 := by
    by_cases hadj : G.Adj a b
    · have h := hx a b hadj
      have h1 : s(a, b) ≠ s(v, a) := by
        intro h'; rw [Sym2.eq_iff] at h'
        rcases h' with ⟨h1, -⟩ | ⟨-, h2⟩
        · subst h1; exact G.irrefl ha
        · subst h2; exact G.irrefl hb
      have h2 : s(a, b) ≠ s(v, b) := by
        intro h'; rw [Sym2.eq_iff] at h'
        rcases h' with ⟨h1, -⟩ | ⟨h1, -⟩
        · subst h1; exact G.irrefl ha
        · exact hab h1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, if_neg h1, if_neg h2] at h
      norm_num at h
      exact abs_eq_zero.1 ((Real.rpow_eq_zero (abs_nonneg _) hr0.ne').1 h.symm)
    · exact hA.2.2 a b hadj
  -- Bessel at `v` against the orthonormal pair `a, b`
  obtain ⟨w, hw⟩ := exists_gram_of_posSemidef hA.2.1
  have hdiag : ∀ k, ⟪w k, w k⟫_ℝ = 1 := by
    intro k; rw [← hw, Matrix.add_apply, one_apply_eq, hA.2.2 k k (G.loopless.irrefl k), add_zero]
  have hoff : ∀ i j, i ≠ j → ⟪w i, w j⟫_ℝ = A i j := by
    intro i j h; rw [← hw, Matrix.add_apply, one_apply_ne h, zero_add]
  have hva' : v ≠ a := G.ne_of_adj ha
  have hvb' : v ≠ b := G.ne_of_adj hb
  set α := A v a
  set β := A v b
  have hbes : α ^ 2 + β ^ 2 ≤ 1 := by
    have h := real_inner_self_nonneg (x := w v - α • w a - β • w b)
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hdiag, hoff v a hva', hoff v b hvb', hoff a b hab, hab0, real_inner_comm (w v) (w a),
      real_inner_comm (w v) (w b), real_inner_comm (w a) (w b), hoff a v hva'.symm,
      hoff b v hvb'.symm] at h
    have e1 : A v a = α := rfl
    have e2 : A v b = β := rfl
    rw [e1, e2] at h
    nlinarith
  -- but `α² = β² = (1/2)^{2/r} > 1/2`
  have hsq : ∀ t : ℝ, |t| ^ r = 1 / 2 → 1 / 2 < t ^ 2 := by
    intro t ht
    have : t ^ 2 = (1 / 2 : ℝ) ^ (2 / r) := by
      rw [← ht, ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hr0.ne',
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [this]
    have h2r : 2 / r < 1 := by rw [div_lt_one hr0]; exact hr
    calc (1 / 2 : ℝ) = (1 / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (1 / 2) ^ (2 / r) := Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) h2r
  have := hsq α (by linarith)
  have := hsq β (by linarith)
  linarith
where
  symm_entry {A : Matrix V V ℝ} (hA : A.IsHermitian) (i j : V) : A i j = A j i := by
    have := hA.apply i j
    simpa using this.symm

/-- **Theorem 4.1, case `r > 2`.** `Q_r(G)` is convex if and only if `Δ(G) ≤ 1`. -/
theorem convex_powerImage_iff_of_two_lt (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℝ}
    (hr : 2 < r) : Convex ℝ (powerImage G r) ↔ ∀ v, G.degree v ≤ 1 := by
  constructor
  · intro hconv v
    by_contra hdeg
    push_neg at hdeg
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hdeg
    exact not_convex_powerImage_of_two_lt G hr ((G.mem_neighborFinset _ _).1 ha)
      ((G.mem_neighborFinset _ _).1 hb) hab hconv
  · intro hdeg
    rw [powerImage_eq_cube G (by linarith) hdeg]
    intro x hx y hy s t hs ht hst e
    refine ⟨by have := (hx e).1; have := (hy e).1; simp only [Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; positivity, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(hx e).2, (hy e).2]

end PSDPowered
