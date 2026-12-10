/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.GramTools
public import PSDPowered.BlockAssignment

/-!
# Stars: convexity of the local powered image for `0 < r ≤ 2` (Paper III, (4.2))

Let `B` be a vertex set whose edges (inside `B`) all contain a fixed vertex `c ∈ B`. The local
powered image `localImage G r B` (the powered image of `G[B]`, extended by zero) is convex for
`0 < r ≤ 2`. This is the convexity of `{x ≥ 0 : ∑_e x_e^{2/r} ≤ 1}` in (4.2), proved without
writing the set explicitly:

* Bessel's inequality at the centre (`PSDPowered.star_bessel`): the leaves adjacent to `c` carry
  orthonormal Gram vectors, so `∑_ℓ A_{cℓ}² ≤ 1`;
* the combined magnitudes `γ_ℓ = (a α_ℓ^r + b β_ℓ^r)^{1/r}` satisfy `γ_ℓ² ≤ a α_ℓ² + b β_ℓ²`
  (convexity of `t ↦ t^{2/r}`), hence `∑ γ_ℓ² ≤ 1`;
* explicit unit vectors realize any star magnitudes with `∑ γ_ℓ² ≤ 1`
  (`w_c = ∑ γ_ℓ e_ℓ + √(1 - ∑ γ_ℓ²) e_c`, `w_v = e_v` otherwise).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex set is a star at `c` if every edge inside it contains `c`. -/
def IsStarAt (G : SimpleGraph V) (B : Finset V) (c : V) : Prop :=
  c ∈ B ∧ ∀ i j, i ∈ B → j ∈ B → G.Adj i j → i = c ∨ j = c

/-- Bessel's inequality at the centre of a star. -/
theorem star_bessel {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V} {c : V}
    (hB : IsStarAt G B c) {A : Matrix V V ℝ} (hA : Feasible G A) :
    ∑ l ∈ B.filter (G.Adj c), A c l ^ 2 ≤ 1 := by
  set L := B.filter (G.Adj c)
  obtain ⟨w, hw1, hw⟩ := exists_unit_gram hA
  have hsym : ∀ i j, A i j = A j i := fun i j => by simpa using (hA.1.apply i j).symm
  have hon : Orthonormal ℝ (fun l : L => w l) := by
    rw [orthonormal_iff_ite]
    rintro ⟨l, hl⟩ ⟨l', hl'⟩
    simp only [Subtype.mk.injEq]
    split_ifs with h
    · subst h; exact hw1 l
    · rw [hw l l' h]
      have hlB : l ∈ B := (Finset.mem_filter.1 hl).1
      have hl'B : l' ∈ B := (Finset.mem_filter.1 hl').1
      have hcl : c ≠ l := G.ne_of_adj (Finset.mem_filter.1 hl).2
      have hcl' : c ≠ l' := G.ne_of_adj (Finset.mem_filter.1 hl').2
      refine hA.2.2 l l' fun hadj => ?_
      rcases hB.2 l l' hlB hl'B hadj with h1 | h1
      · exact hcl h1.symm
      · exact hcl' h1.symm
  have hbes := hon.sum_inner_products_le (w c) (s := Finset.univ)
  have hnorm : ‖w c‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hw1]
  rw [hnorm] at hbes
  rw [← Finset.sum_coe_sort L]
  calc ∑ l : L, A c l ^ 2 = ∑ l : L, ‖⟪w l, w c⟫_ℝ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun ⟨l, hl⟩ _ => ?_
        have hcl : c ≠ l := G.ne_of_adj (Finset.mem_filter.1 hl).2
        rw [Real.norm_eq_abs, sq_abs, hw l c hcl.symm, hsym]
    _ ≤ 1 := hbes

/-- Realization of star magnitudes `γ` (supported on the leaves `L` of `c`) with `∑ γ² ≤ 1`. -/
theorem star_realize (G : SimpleGraph V) {c : V} (L : Finset V) (hL : ∀ l ∈ L, G.Adj c l)
    (γ : V → ℝ) (hγ : ∑ l ∈ L, γ l ^ 2 ≤ 1) :
    ∃ w : V → EuclideanSpace ℝ V, (∀ i, ⟪w i, w i⟫_ℝ = 1) ∧
      (∀ i j, i ≠ j → ⟪w i, w j⟫_ℝ =
        if i = c ∧ j ∈ L then γ j else if j = c ∧ i ∈ L then γ i else 0) := by
  have hcL : c ∉ L := fun h => G.loopless.irrefl c (hL c h)
  set t := Real.sqrt (1 - ∑ l ∈ L, γ l ^ 2)
  have ht : t ^ 2 = 1 - ∑ l ∈ L, γ l ^ 2 := Real.sq_sqrt (by linarith)
  let e : V → EuclideanSpace ℝ V := fun v => EuclideanSpace.single v 1
  have hee : ∀ u v, ⟪e u, e v⟫_ℝ = if u = v then 1 else 0 := by
    intro u v
    simp only [e, EuclideanSpace.inner_single_left]
    by_cases h : u = v
    · simp [h]
    · simp [h, Ne.symm h]
  let wc : EuclideanSpace ℝ V := ∑ l ∈ L, γ l • e l + t • e c
  have hwc_e : ∀ v, v ≠ c → ⟪wc, e v⟫_ℝ = if v ∈ L then γ v else 0 := by
    intro v hv
    simp only [wc, inner_add_left, sum_inner, real_inner_smul_left, hee, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Ne.symm hv, if_false, add_zero]
  have hwc_wc : ⟪wc, wc⟫_ℝ = 1 := by
    have h1 : ⟪wc, e c⟫_ℝ = t := by
      simp only [wc, inner_add_left, sum_inner, real_inner_smul_left, hee, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', hcL, if_false, if_true, zero_add]
    have h2 : ⟪wc, ∑ l ∈ L, γ l • e l⟫_ℝ = ∑ l ∈ L, γ l ^ 2 := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [real_inner_smul_right, hwc_e l (fun h => hcL (h ▸ hl)), if_pos hl]
      ring
    calc ⟪wc, wc⟫_ℝ = ⟪wc, ∑ l ∈ L, γ l • e l⟫_ℝ + t * ⟪wc, e c⟫_ℝ := by
          conv_lhs => rw [show wc = ∑ l ∈ L, γ l • e l + t • e c from rfl]
          rw [inner_add_right, real_inner_smul_right]
      _ = 1 := by rw [h1, h2, ← sq, ht]; ring
  refine ⟨fun v => if v = c then wc else e v, fun i => ?_, fun i j hij => ?_⟩
  · by_cases h : i = c
    · subst h; simp only [if_pos rfl]; exact hwc_wc
    · simp only [if_neg h]; rw [hee, if_pos rfl]
  · by_cases hi : i = c
    · subst hi
      have hj : j ≠ i := Ne.symm hij
      simp only [hj, true_and, false_and, if_true, if_false]
      rw [hwc_e j hj]
    · by_cases hj : j = c
      · subst hj
        simp only [hi, true_and, false_and, if_true, if_false]
        rw [real_inner_comm, hwc_e i hi]
      · simp [hi, hj, hee, hij]

/-- **Convexity for stars** (`0 < r ≤ 2`, the set (4.2)). -/
theorem convex_localImage_star (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℝ} (hr0 : 0 < r)
    (hr2 : r ≤ 2) {B : Finset V} {c : V} (hB : IsStarAt G B c) :
    Convex ℝ (localImage G r B) := by
  rintro x ⟨A, hA, hAS, hx⟩ y ⟨A', hA', hAS', hy⟩ a b ha hb hab
  set L := B.filter (G.Adj c) with hLdef
  have hLadj : ∀ l ∈ L, G.Adj c l := fun l hl => (Finset.mem_filter.1 hl).2
  let γ : V → ℝ := fun l => (a * |A c l| ^ r + b * |A' c l| ^ r) ^ (1 / r)
  have hγnn : ∀ l, 0 ≤ a * |A c l| ^ r + b * |A' c l| ^ r := fun l => by positivity
  have hγpow : ∀ l, γ l ^ r = a * |A c l| ^ r + b * |A' c l| ^ r := fun l => by
    simp only [γ]
    rw [← Real.rpow_mul (hγnn l), one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hγsq : ∀ l, γ l ^ 2 ≤ a * A c l ^ 2 + b * A' c l ^ 2 := by
    intro l
    have hp : (1 : ℝ) ≤ 2 / r := by rw [le_div_iff₀ hr0]; linarith
    have hc := (convexOn_rpow hp).2 (Set.mem_Ici.2 (Real.rpow_nonneg (abs_nonneg (A c l)) r))
      (Set.mem_Ici.2 (Real.rpow_nonneg (abs_nonneg (A' c l)) r)) ha hb hab
    simp only [smul_eq_mul] at hc
    have e : ∀ t : ℝ, 0 ≤ t → (t ^ r) ^ (2 / r) = t ^ 2 := fun t ht => by
      rw [← Real.rpow_mul ht, mul_div_cancel₀ _ hr0.ne', show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [e _ (abs_nonneg _), e _ (abs_nonneg _), sq_abs, sq_abs] at hc
    have e2 : γ l ^ 2 = (a * |A c l| ^ r + b * |A' c l| ^ r) ^ (2 / r) := by
      simp only [γ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hγnn l)]
      congr 1; push_cast; ring
    rw [e2]; exact hc
  have hsum : ∑ l ∈ L, γ l ^ 2 ≤ 1 := by
    calc ∑ l ∈ L, γ l ^ 2 ≤ ∑ l ∈ L, (a * A c l ^ 2 + b * A' c l ^ 2) :=
          Finset.sum_le_sum fun l _ => hγsq l
      _ = a * ∑ l ∈ L, A c l ^ 2 + b * ∑ l ∈ L, A' c l ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * 1 + b * 1 := by
          gcongr
          · exact star_bessel hB hA
          · exact star_bessel hB hA'
      _ = 1 := by rw [mul_one, mul_one, hab]
  obtain ⟨w, hw1, hw⟩ := star_realize G L hLadj γ hsum
  have hLB : ∀ l ∈ L, l ∈ B := fun l hl => (Finset.mem_filter.1 hl).1
  -- entries off the star vanish
  have hzero : ∀ (M : Matrix V V ℝ), Feasible G M → (∀ i j, M i j ≠ 0 → i ∈ B ∧ j ∈ B) →
      ∀ i j, ¬ (i = c ∧ j ∈ L) → ¬ (j = c ∧ i ∈ L) → M i j = 0 := by
    intro M hM hMS i j h1 h2
    by_contra hne
    obtain ⟨hi, hj⟩ := hMS i j hne
    have hadj : G.Adj i j := by
      by_contra hn; exact hne (hM.2.2 i j hn)
    rcases hB.2 i j hi hj hadj with rfl | rfl
    · exact h1 ⟨rfl, Finset.mem_filter.2 ⟨hj, hadj⟩⟩
    · exact h2 ⟨rfl, Finset.mem_filter.2 ⟨hi, hadj.symm⟩⟩
  refine ⟨corr w, feasible_corr G hw1 ?_, ?_, fun i j h => ?_⟩
  · intro i j hij hadj
    rw [hw i j hij]
    split_ifs with h1 h2
    · exact absurd (h1.1 ▸ hLadj j h1.2) hadj
    · exact absurd (h2.1 ▸ (hLadj i h2.2).symm) hadj
    · rfl
  · intro i j hne
    simp only [corr] at hne
    split_ifs at hne with hij
    · exact absurd rfl hne
    rw [hw i j hij] at hne
    split_ifs at hne with h1 h2
    · exact ⟨h1.1 ▸ hB.1, hLB j h1.2⟩
    · exact ⟨hLB i h2.2, h2.1 ▸ hB.1⟩
    · exact absurd rfl hne
  · have hij : i ≠ j := G.ne_of_adj h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx i j h, hy i j h, corr, if_neg hij,
      hw i j hij]
    have hsymA : ∀ i j, A i j = A j i := fun i j => by simpa using (hA.1.apply i j).symm
    have hsymA' : ∀ i j, A' i j = A' j i := fun i j => by simpa using (hA'.1.apply i j).symm
    split_ifs with h1 h2
    · obtain ⟨rfl, -⟩ := h1
      rw [abs_of_nonneg (Real.rpow_nonneg (hγnn j) _), hγpow]
    · obtain ⟨rfl, -⟩ := h2
      rw [abs_of_nonneg (Real.rpow_nonneg (hγnn i) _), hγpow, hsymA i, hsymA' i]
    · rw [hzero A hA hAS i j h1 h2, hzero A' hA' hAS' i j h1 h2, abs_zero,
        Real.zero_rpow hr0.ne']
      ring

end PSDPowered
