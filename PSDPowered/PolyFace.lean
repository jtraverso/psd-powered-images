/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.Basic
public import MatchingPolytope.PSDClassification

/-!
# Polyhedrality of `H_r(G)`: faces, the Paper II bridge, and exponents below two

Paper III, Theorem 3.1, first part.

* `PSDPowered.IsPolytope`: the convex hull of a finite set.
* `PSDPowered.face_aux`: if `g ≥ 0` on `s` and `φ ≤ M` on `s ∩ {g = 0}`, then on
  `conv s ∩ {g = 0}` we have `φ ≤ M`, and points with `φ = M` lie in
  `conv (s ∩ {g = 0} ∩ {φ = M})` (the face argument of Lemma 2.1).
* `PSDPowered.powerVectors_eq`: the Paper II set `PSDEdmonds.powerVectors G r` is `Q_r(G)`.
* `PSDPowered.isPolytope_powerHull_of`: the sufficiency in (3.1), from Paper II, Theorem 5.2
  (`PSDEdmonds.power_convexHull_classification`) and Edmonds' theorem, both imported.
* `PSDPowered.not_isPolytope_powerHull_of_lt_two`: for `0 < r < 2`, a vertex with two
  neighbours makes `H_r(G)` non-polyhedral (the curved face `x^{2/r} + y^{2/r} ≤ 1`).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A polytope: the convex hull of a finite set. -/
def IsPolytope {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E) : Prop :=
  ∃ t : Set E, t.Finite ∧ s = convexHull ℝ t

/-- The face argument (Lemma 2.1) in the form used for polyhedrality. -/
theorem face_aux {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} (g φ : E →ₗ[ℝ] ℝ)
    (M : ℝ) (hg : ∀ x ∈ s, 0 ≤ g x) (hφ : ∀ x ∈ s, g x = 0 → φ x ≤ M) {y : E}
    (hy : y ∈ convexHull ℝ s) (hgy : g y = 0) :
    φ y ≤ M ∧ (φ y = M → y ∈ convexHull ℝ {x | x ∈ s ∧ g x = 0 ∧ φ x = M}) := by
  classical
  rw [convexHull_eq] at hy
  obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := hy
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hgy ⊢
  simp only [map_sum, map_smul, smul_eq_mul] at hgy ⊢
  have hzero : ∀ i ∈ t, w i ≠ 0 → g (z i) = 0 := by
    intro i hi hwi
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj => mul_nonneg (hw0 j hj) (hg _ (hz j hj)))).1 hgy i hi
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hwi
    · exact h
  have hle : ∀ i ∈ t, w i * φ (z i) ≤ w i * M := by
    intro i hi
    by_cases hwi : w i = 0
    · simp [hwi]
    · exact mul_le_mul_of_nonneg_left (hφ _ (hz i hi) (hzero i hi hwi)) (hw0 i hi)
  have hsum : ∑ i ∈ t, w i * φ (z i) ≤ M := by
    calc _ ≤ ∑ i ∈ t, w i * M := Finset.sum_le_sum hle
      _ = M := by rw [← Finset.sum_mul, hw1, one_mul]
  refine ⟨hsum, fun heq => ?_⟩
  have heq' : ∀ i ∈ t, w i * φ (z i) = w i * M := by
    have : ∑ i ∈ t, (w i * M - w i * φ (z i)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, heq, sub_self]
    intro i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => sub_nonneg.2 (hle j hj))).1 this i hi
    linarith
  have hy : ∑ i ∈ t, w i • z i = (t.filter fun i => w i ≠ 0).centerMass w z := by
    rw [Finset.centerMass_filter_ne_zero, Finset.centerMass_eq_of_sum_1 _ _ hw1]
  rw [hy]
  apply Finset.centerMass_mem_convexHull
  · intro i hi; exact hw0 i (Finset.mem_filter.1 hi).1
  · rw [Finset.sum_filter_ne_zero, hw1]; exact one_pos
  · intro i hi
    obtain ⟨hi, hwi⟩ := Finset.mem_filter.1 hi
    exact ⟨hz i hi, hzero i hi hwi, mul_left_cancel₀ hwi (heq' i hi)⟩

/-- A point that is the only point of `s` reachable in a face lies in every finite generating
set of `conv s`. -/
theorem mem_of_unique_face {E : Type*} [AddCommGroup E] [Module ℝ E] {s F : Set E}
    (hF : convexHull ℝ F = convexHull ℝ s) (g φ : E →ₗ[ℝ] ℝ) (M : ℝ)
    (hg : ∀ x ∈ s, 0 ≤ g x) (hφ : ∀ x ∈ s, g x = 0 → φ x ≤ M) {P : E}
    (huniq : ∀ x ∈ s, g x = 0 → φ x = M → x = P) (hP : P ∈ s) (hgP : g P = 0) (hφP : φ P = M) :
    P ∈ F := by
  have hFs : ∀ f ∈ F, f ∈ convexHull ℝ s := fun f hf => hF ▸ subset_convexHull ℝ F hf
  have hgF : ∀ f ∈ F, 0 ≤ g f := by
    intro f hf
    have hset : convexHull ℝ s ⊆ {x | 0 ≤ g x} :=
      convexHull_min hg (by
        intro x hx y hy a b ha hb _
        simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
        positivity)
    exact hset (hFs f hf)
  have hφF : ∀ f ∈ F, g f = 0 → φ f ≤ M := fun f hf hgf => (face_aux g φ M hg hφ (hFs f hf) hgf).1
  have hPF : P ∈ convexHull ℝ F := hF ▸ subset_convexHull ℝ s hP
  have h1 := (face_aux g φ M hgF hφF hPF hgP).2 hφP
  have hsub : {x | x ∈ F ∧ g x = 0 ∧ φ x = M} ⊆ {P} := by
    rintro f ⟨hf, hgf, hφf⟩
    have h2 := (face_aux g φ M hg hφ (hFs f hf) hgf).2 hφf
    have h3 : {x | x ∈ s ∧ g x = 0 ∧ φ x = M} ⊆ {P} := fun x ⟨hx, hgx, hφx⟩ => huniq x hx hgx hφx
    have := convexHull_mono h3 h2
    rwa [convexHull_singleton] at this
  by_contra hPnot
  have hempty : {x | x ∈ F ∧ g x = 0 ∧ φ x = M} = ∅ := by
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro hf
    have := hsub hf
    rw [Set.mem_singleton_iff] at this
    exact hPnot (this ▸ hf.1)
  rw [hempty, convexHull_empty] at h1
  exact h1

/-! ## The bridge with Paper II -/

theorem powerVectors_eq (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) :
    PSDEdmonds.powerVectors G r = powerImage G r := by
  ext x
  constructor
  · rintro ⟨y, ⟨A, hA, hpsd, hs, rfl⟩, rfl⟩
    refine ⟨A, ⟨hA, hpsd, hs⟩, fun i j h => ?_⟩
    simp only
    rw [PSDEdmonds.edgeSquare_pair G A hA i j h, PSDEdmonds.square_rpow_eq_abs_rpow]
  · rintro ⟨A, ⟨hA, hpsd, hs⟩, hx⟩
    refine ⟨PSDEdmonds.edgeSquare G A hA, ⟨A, hA, hpsd, hs, rfl⟩, ?_⟩
    refine edge_funext fun i j h => ?_
    rw [hx i j h, PSDEdmonds.edgeSquare_pair G A hA i j h, PSDEdmonds.square_rpow_eq_abs_rpow]

/-- **Theorem 3.1, sufficiency** (via Paper II, Theorem 5.2, and Edmonds' theorem). -/
theorem isPolytope_powerHull_of (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℝ} (hr : 0 < r)
    (h : if 2 ≤ r then (∀ i j k, G.Adj i j → G.Adj j k → ¬ G.Adj k i)
      else ∀ v, G.degree v ≤ 1) : IsPolytope (powerHull G r) := by
  refine ⟨MatchingPolytope.matchingVectors G, PSDEdmonds.matchingVectors_finite G, ?_⟩
  have := (PSDEdmonds.power_convexHull_classification G r hr).2 h
  rw [powerVectors_eq] at this
  rw [powerHull, this, MatchingPolytope.edmonds_matching_polytope]

/-! ## Small supports -/

/-- The quadratic form of `I + A` when `A` is supported on `U × U`. -/
theorem quad_one_add_support (A : Matrix V V ℝ) (U : Finset V)
    (hU : ∀ i j, A i j ≠ 0 → i ∈ U ∧ j ∈ U) (y : V → ℝ) :
    ∑ i, ∑ j, y i * ((1 : Matrix V V ℝ) + A) i j * y j =
      ∑ i, y i ^ 2 + ∑ i ∈ U, ∑ j ∈ U, y i * A i j * y j := by
  rw [quad_one_add]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ U)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ U)]
    intro j _ hj
    by_cases h : A i j = 0
    · simp [h]
    · exact absurd (hU i j h).2 hj
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : A i j = 0
    · simp [h]
    · exact absurd (hU i j h).1 hi

theorem sum_sq_three_le {v a b : V} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b) (y : V → ℝ) :
    y v ^ 2 + y a ^ 2 + y b ^ 2 ≤ ∑ i, y i ^ 2 := by
  have h := Finset.sum_le_univ_sum_of_nonneg (s := ({v, a, b} : Finset V))
    (f := fun i => y i ^ 2) (fun i => sq_nonneg _)
  rw [Finset.sum_insert (by simp [hva, hvb]), Finset.sum_insert (by simp [hab]),
    Finset.sum_singleton] at h
  linarith

/-- Bessel's inequality at `v` against two orthogonal unit vectors `a, b`. -/
theorem bessel_pair {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : Feasible G A) {v a b : V}
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b) (hab0 : A a b = 0) :
    A v a ^ 2 + A v b ^ 2 ≤ 1 := by
  have hsymm : ∀ i j, A i j = A j i := fun i j => by simpa using (hA.1.apply i j).symm
  have hq := (posSemidef_iff_quad.1 hA.2.1).2
    (fun i => if i = v then 1 else if i = a then -A v a else if i = b then -A v b else 0)
  rw [quad_one_add] at hq
  have hdiag : ∀ k, A k k = 0 := fun k => hA.2.2 k k (G.loopless.irrefl k)
  -- the support of the test vector is `{v, a, b}`
  set y : V → ℝ := fun i => if i = v then 1 else if i = a then -A v a else if i = b then -A v b
    else 0 with hy
  have hysupp : ∀ i, i ∉ ({v, a, b} : Finset V) → y i = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [hy, hi.1, hi.2.1, hi.2.2]
  have hsq : ∑ i, y i ^ 2 = 1 + A v a ^ 2 + A v b ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({v, a, b} : Finset V))
      (fun i _ hi => by rw [hysupp i hi]; ring)]
    rw [Finset.sum_insert (by simp [hva, hvb]), Finset.sum_insert (by simp [hab]),
      Finset.sum_singleton]
    simp [hy, hva.symm, hvb.symm, hab.symm, hab]
    ring
  have hcross : ∑ i, ∑ j, y i * A i j * y j = -2 * A v a ^ 2 - 2 * A v b ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({v, a, b} : Finset V))
      (fun i _ hi => by simp [hysupp i hi])]
    have hin : ∀ i ∈ ({v, a, b} : Finset V), ∑ j, y i * A i j * y j =
        ∑ j ∈ ({v, a, b} : Finset V), y i * A i j * y j := by
      intro i _
      rw [← Finset.sum_subset (Finset.subset_univ ({v, a, b} : Finset V))
        (fun j _ hj => by simp [hysupp j hj])]
    rw [Finset.sum_congr rfl hin]
    simp only [Finset.sum_insert (show v ∉ ({a, b} : Finset V) by simp [hva, hvb]),
      Finset.sum_insert (show a ∉ ({b} : Finset V) by simp [hab]), Finset.sum_singleton]
    simp [hy, hva.symm, hvb.symm, hab.symm, hab, hva, hvb, hdiag, hab0, hsymm b a, hsymm a v,
      hsymm b v]
    ring
  rw [hsq, hcross] at hq
  linarith

end PSDPowered
