/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.GramTools

/-!
# Forests: convexity of `Q_r` for `0 < r ≤ 1` (Paper III, §4.2, sufficiency)

* `PSDPowered.exists_switching`: on a forest, every symmetric sign pattern can be switched at
  vertices (`s : V → {±1}`) so that every edge entry becomes nonpositive. The switching is the
  product of the edge signs along the unique path from a root of each component.
* `PSDPowered.quad_abs_le_of_acyclic`: consequently, on a forest, `I + A ⪰ 0` implies
  `I - |A| ⪰ 0`, i.e. `∑_{ij} y_i |A_ij| y_j ≤ ∑_i y_i²`.
* `PSDPowered.convex_powerImage_of_isAcyclic`: **Theorem 4.1, sufficiency for forests.** For
  `0 < r ≤ 1`, `Q_r(F)` is convex. Given realizations `A, B` and weights `a + b = 1`, the matrix
  `C_ij = -(a|A_ij|^r + b|B_ij|^r)^{1/r}` realizes the combination: the power mean of order
  `r ≤ 1` is at most the arithmetic mean, and the nonnegative matrix `a|A| + b|B|` has
  `I - (a|A| + b|B|) ⪰ 0` (monotonicity of the Rayleigh quotient under absolute values).
  This is the argument of (4.7) written without eigenvalues.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Switching on forests -/

section Switching

variable {G : SimpleGraph V}

/-- The sign attached to a dart: `-1` if the entry is positive, `1` otherwise. -/
def dartSign (A : Matrix V V ℝ) (d : G.Dart) : ℝ := if 0 < A d.fst d.snd then -1 else 1

/-- The product of the dart signs along a walk. -/
def walkSign (A : Matrix V V ℝ) {u v : V} (p : G.Walk u v) : ℝ :=
  (p.darts.map (dartSign A)).prod

theorem walkSign_concat (A : Matrix V V ℝ) {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    walkSign A (p.concat h) = walkSign A p * dartSign A ⟨(v, w), h⟩ := by
  simp [walkSign, SimpleGraph.Walk.darts_concat, List.concat_eq_append, List.prod_append]

theorem walkSign_sq (A : Matrix V V ℝ) {u v : V} (p : G.Walk u v) : walkSign A p ^ 2 = 1 := by
  unfold walkSign
  induction p.darts with
  | nil => simp
  | cons d l ih =>
    rw [List.map_cons, List.prod_cons, mul_pow, ih, mul_one]
    unfold dartSign; split_ifs <;> norm_num

/-- For adjacent `u, v` and paths from a common root, the signs differ by the edge sign. -/
theorem walkSign_adj (hG : G.IsAcyclic) (A : Matrix V V ℝ) (hA : ∀ i j, A i j = A j i)
    {x u v : V} {p : G.Walk x u} {q : G.Walk x v} (hp : p.IsPath) (hq : q.IsPath)
    (hadj : G.Adj u v) :
    walkSign A p * walkSign A q * (if 0 < A u v then -1 else 1) = 1 := by
  have hs : dartSign A (⟨(v, u), hadj.symm⟩ : G.Dart) = if 0 < A u v then -1 else 1 := by
    simp [dartSign, hA v u]
  have hs' : dartSign A (⟨(u, v), hadj⟩ : G.Dart) = if 0 < A u v then -1 else 1 := by
    simp [dartSign]
  have hsq : (if 0 < A u v then (-1 : ℝ) else 1) ^ 2 = 1 := by split_ifs <;> norm_num
  by_cases hu : u ∈ q.support
  · rw [hG.path_concat hp hq hadj hu, walkSign_concat, hs']
    have := walkSign_sq A p
    nlinarith [this, hsq]
  · have hv := hG.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq hadj hu
    rw [hG.path_concat hq hp hadj.symm hv, walkSign_concat, hs]
    have := walkSign_sq A q
    nlinarith [this, hsq]

/-- **Switching on forests.** For a symmetric matrix `A` on a forest there are signs `s` with
`s_i s_j A_ij ≤ 0` on every edge. -/
theorem exists_switching (hG : G.IsAcyclic) (A : Matrix V V ℝ) (hA : ∀ i j, A i j = A j i) :
    ∃ s : V → ℝ, (∀ i, s i ^ 2 = 1) ∧ ∀ i j, G.Adj i j → s i * s j * A i j ≤ 0 := by
  classical
  let root : V → V := fun v => (G.connectedComponentMk v).nonempty_supp.some
  have hroot : ∀ v, G.Reachable (root v) v := fun v =>
    SimpleGraph.ConnectedComponent.exact
      ((G.connectedComponentMk v).nonempty_supp.some_mem)
  let P : ∀ v, G.Walk (root v) v := fun v => (hroot v).some.bypass
  have hP : ∀ v, (P v).IsPath := fun v => SimpleGraph.Walk.bypass_isPath _
  refine ⟨fun v => walkSign A (P v), fun v => walkSign_sq A _, fun u v hadj => ?_⟩
  have hr : root v = root u := by
    simp only [root]
    rw [SimpleGraph.ConnectedComponent.sound hadj.reachable]
  have key := walkSign_adj hG A hA (hP u) ((SimpleGraph.Walk.isPath_copy _ hr rfl).2 (hP v)) hadj
  have hcopy : walkSign A ((P v).copy hr rfl) = walkSign A (P v) := by
    simp [walkSign]
  rw [hcopy] at key
  by_cases h : 0 < A u v
  · rw [if_pos h] at key
    have : walkSign A (P u) * walkSign A (P v) = -1 := by linarith
    show walkSign A (P u) * walkSign A (P v) * A u v ≤ 0
    rw [this]; linarith
  · rw [if_neg h] at key
    show walkSign A (P u) * walkSign A (P v) * A u v ≤ 0
    rw [mul_one] at key
    rw [key]; linarith

end Switching

/-- On a forest, a feasible correction satisfies `∑ y_i |A_ij| y_j ≤ ∑ y_i²`. -/
theorem quad_abs_le_of_acyclic {G : SimpleGraph V} (hG : G.IsAcyclic) {A : Matrix V V ℝ}
    (hA : Feasible G A) (y : V → ℝ) :
    ∑ i, ∑ j, y i * |A i j| * y j ≤ ∑ i, y i ^ 2 := by
  have hsym : ∀ i j, A i j = A j i := fun i j => by simpa using (hA.1.apply i j).symm
  obtain ⟨s, hs1, hs⟩ := exists_switching hG A hsym
  have hq := (posSemidef_iff_quad.1 hA.2.1).2 (fun i => s i * y i)
  rw [quad_one_add] at hq
  have h1 : ∑ i, (s i * y i) ^ 2 = ∑ i, y i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [mul_pow, hs1, one_mul]
  have h2 : ∀ i j, s i * y i * A i j * (s j * y j) = -(y i * |A i j| * y j) := by
    intro i j
    by_cases hij : G.Adj i j
    · have hle := hs i j hij
      have habs : |s i * s j * A i j| = |A i j| := by
        rw [abs_mul, abs_mul]
        have : |s i| = 1 :=
          (pow_eq_one_iff_of_nonneg (abs_nonneg (s i)) two_ne_zero).1 (by rw [sq_abs]; exact hs1 i)
        have h' : |s j| = 1 :=
          (pow_eq_one_iff_of_nonneg (abs_nonneg (s j)) two_ne_zero).1 (by rw [sq_abs]; exact hs1 j)
        rw [this, h', one_mul, one_mul]
      rw [abs_of_nonpos hle] at habs
      calc s i * y i * A i j * (s j * y j) = y i * (s i * s j * A i j) * y j := by ring
        _ = -(y i * |A i j| * y j) := by rw [← habs]; ring
    · rw [hA.2.2 i j hij]; simp
  simp only [h1, h2, Finset.sum_neg_distrib] at hq
  linarith

/-- **Theorem 4.1, sufficiency for forests (`0 < r ≤ 1`).** -/
theorem convex_powerImage_of_isAcyclic (G : SimpleGraph V) (hG : G.IsAcyclic) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) : Convex ℝ (powerImage G r) := by
  rintro x ⟨A, hA, hx⟩ y ⟨B, hB, hy⟩ a b ha hb hab
  have hAs : ∀ i j, A i j = A j i := fun i j => by simpa using (hA.1.apply i j).symm
  have hBs : ∀ i j, B i j = B j i := fun i j => by simpa using (hB.1.apply i j).symm
  -- the power mean
  let M : Matrix V V ℝ := fun i j => (a * |A i j| ^ r + b * |B i j| ^ r) ^ (1 / r)
  have hMnn : ∀ i j, 0 ≤ a * |A i j| ^ r + b * |B i j| ^ r := fun i j => by positivity
  have hMle : ∀ i j, M i j ≤ a * |A i j| + b * |B i j| := by
    intro i j
    have hp : (1 : ℝ) ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
    have hc := (convexOn_rpow hp).2 (Set.mem_Ici.2 (Real.rpow_nonneg (abs_nonneg (A i j)) r))
      (Set.mem_Ici.2 (Real.rpow_nonneg (abs_nonneg (B i j)) r)) ha hb hab
    simp only [smul_eq_mul] at hc
    have e : ∀ t : ℝ, 0 ≤ t → (t ^ r) ^ (1 / r) = t := fun t ht => by
      rw [← Real.rpow_mul ht, mul_one_div_cancel hr0.ne', Real.rpow_one]
    rw [e _ (abs_nonneg _), e _ (abs_nonneg _)] at hc
    exact hc
  have hMnn' : ∀ i j, 0 ≤ M i j := fun i j => Real.rpow_nonneg (hMnn i j) _
  have hMs : ∀ i j, M i j = M j i := fun i j => by simp only [M, hAs i j, hBs i j]
  let C : Matrix V V ℝ := fun i j => -M i j
  refine ⟨C, ⟨IsHermitian.ext fun i j => ?_, ?_, fun i j h => ?_⟩, fun i j h => ?_⟩
  · simp [C, hMs j i]
  · rw [posSemidef_iff_quad]
    refine ⟨IsHermitian.ext fun i j => ?_, fun z => ?_⟩
    · change star ((1 : Matrix V V ℝ) j i + -M j i) = (1 : Matrix V V ℝ) i j + -M i j
      rw [hMs j i, star_trivial]
      by_cases h : i = j
      · subst h; rfl
      · rw [one_apply_ne h, one_apply_ne (Ne.symm h)]
    rw [quad_one_add]
    have hA' := quad_abs_le_of_acyclic hG hA (fun i => |z i|)
    have hB' := quad_abs_le_of_acyclic hG hB (fun i => |z i|)
    simp only [sq_abs] at hA' hB'
    have hbound : ∀ i j, -(|z i| * (a * |A i j| + b * |B i j|) * |z j|) ≤ z i * C i j * z j := by
      intro i j
      simp only [C]
      have h1 : |z i * M i j * z j| ≤ |z i| * (a * |A i j| + b * |B i j|) * |z j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hMnn' i j)]
        gcongr
        exact hMle i j
      have h2 := le_abs_self (z i * M i j * z j)
      have h3 : z i * -M i j * z j = -(z i * M i j * z j) := by ring
      rw [h3]
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hbound i j
    have hexp : ∑ i, ∑ j, -(|z i| * (a * |A i j| + b * |B i j|) * |z j|) =
        -(a * ∑ i, ∑ j, |z i| * |A i j| * |z j|) - b * ∑ i, ∑ j, |z i| * |B i j| * |z j| := by
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hexp] at hsum
    have k1 := mul_le_mul_of_nonneg_left hA' ha
    have k2 := mul_le_mul_of_nonneg_left hB' hb
    have k3 : a * ∑ i, z i ^ 2 + b * ∑ i, z i ^ 2 = ∑ i, z i ^ 2 := by
      rw [← add_mul, hab, one_mul]
    linarith
  · simp only [C, neg_eq_zero, M]
    rw [hA.2.2 i j h, hB.2.2 i j h, abs_zero, Real.zero_rpow hr0.ne']
    simp [Real.zero_rpow (inv_pos.2 hr0).ne']
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx i j h, hy i j h, C,
      Matrix.neg_apply, abs_neg, M]
    rw [abs_of_nonneg (Real.rpow_nonneg (hMnn i j) _), ← Real.rpow_mul (hMnn i j),
      one_div_mul_cancel hr0.ne', Real.rpow_one]

end PSDPowered
