/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.TriangleTwo
public import PSDPowered.BlockAssignment

/-!
# Triangles inside a graph: the local squared image

For a triangle `u, w, z` of `G`, the local squared image `localImage G 2 {u, w, z}` consists of
the edge vectors vanishing off the triangle whose three triangle coordinates lie in
`Q₂(K₃) = sqTri` (`PSDPowered.mem_localImage_triangle_iff`). Hence it is convex
(`PSDPowered.convex_localImage_triangle`), by Proposition 2.2.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The quadratic form of a symmetric zero-diagonal matrix supported on `{u, w, z}²`. -/
theorem quad_three {A : Matrix V V ℝ} {u w z : V} (huw : u ≠ w) (huz : u ≠ z) (hwz : w ≠ z)
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0)
    (hsupp : ∀ i j, A i j ≠ 0 → i ∈ ({u, w, z} : Finset V) ∧ j ∈ ({u, w, z} : Finset V))
    (y : V → ℝ) :
    ∑ i, ∑ j, y i * A i j * y j =
      2 * (A u w * y u * y w + A u z * y u * y z + A w z * y w * y z) := by
  set T : Finset V := {u, w, z}
  have hin : ∀ i, ∑ j, y i * A i j * y j = ∑ j ∈ T, y i * A i j * y j := by
    intro i
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    intro j _ hj
    by_cases h : A i j = 0
    · simp [h]
    · exact absurd (hsupp i j h).2 hj
  have hout : ∑ i, ∑ j ∈ T, y i * A i j * y j = ∑ i ∈ T, ∑ j ∈ T, y i * A i j * y j := by
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : A i j = 0
    · simp [h]
    · exact absurd (hsupp i j h).1 hi
  rw [Finset.sum_congr rfl fun i _ => hin i, hout]
  simp only [T, Finset.sum_insert (show u ∉ ({w, z} : Finset V) by simp [huw, huz]),
    Finset.sum_insert (show w ∉ ({z} : Finset V) by simp [hwz]), Finset.sum_singleton,
    hdiag, hsym w u, hsym z u, hsym z w]
  ring

/-- Membership in the local squared image of a triangle. -/
theorem mem_localImage_triangle_iff {G : SimpleGraph V} {u w z : V} (huw : G.Adj u w)
    (huz : G.Adj u z) (hwz : G.Adj w z) (x : G.edgeSet → ℝ) :
    x ∈ localImage G 2 {u, w, z} ↔
      (∀ i j (h : G.Adj i j), ¬ (i ∈ ({u, w, z} : Finset V) ∧ j ∈ ({u, w, z} : Finset V)) →
        x ⟨s(i, j), G.mem_edgeSet.2 h⟩ = 0) ∧
      (x ⟨s(u, w), G.mem_edgeSet.2 huw⟩, x ⟨s(u, z), G.mem_edgeSet.2 huz⟩,
        x ⟨s(w, z), G.mem_edgeSet.2 hwz⟩) ∈ sqTri := by
  have huw' := G.ne_of_adj huw
  have huz' := G.ne_of_adj huz
  have hwz' := G.ne_of_adj hwz
  have hpow : ∀ t : ℝ, |t| ^ (2 : ℝ) = t ^ 2 := fun t => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  constructor
  · rintro ⟨A, hA, hAS, hx⟩
    have hsym : ∀ i j, A i j = A j i := fun i j => by simpa using (hA.1.apply i j).symm
    have hdiag : ∀ i, A i i = 0 := fun i => hA.2.2 i i (G.loopless.irrefl i)
    refine ⟨fun i j h hij => ?_, ?_⟩
    · rw [hx i j h]
      have : A i j = 0 := by
        by_contra hne; exact hij (hAS i j hne)
      rw [this, abs_zero, Real.zero_rpow (by norm_num)]
    · rw [hx u w huw, hx u z huz, hx w z hwz, hpow, hpow, hpow]
      refine ⟨A u w, A u z, A w z, fun y₁ y₂ y₃ => ?_, rfl⟩
      let Y : V → ℝ := fun v => if v = u then y₁ else if v = w then y₂ else if v = z then y₃
        else 0
      have hq := (posSemidef_iff_quad.1 hA.2.1).2 Y
      rw [quad_one_add, quad_three huw' huz' hwz' hsym hdiag hAS] at hq
      have hY : ∀ v, v ∉ ({u, w, z} : Finset V) → Y v = 0 := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [Y, hv.1, hv.2.1, hv.2.2]
      have hsq : ∑ v, Y v ^ 2 = y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({u, w, z} : Finset V))
          (fun v _ hv => by rw [hY v hv]; ring)]
        rw [Finset.sum_insert (by simp [huw', huz']), Finset.sum_insert (by simp [hwz']),
          Finset.sum_singleton]
        simp [Y, huw', huz', hwz', huw'.symm, huz'.symm, hwz'.symm]
        ring
      have hYu : Y u = y₁ := by simp [Y]
      have hYw : Y w = y₂ := by simp [Y, huw'.symm]
      have hYz : Y z = y₃ := by simp [Y, huz'.symm, hwz'.symm]
      rw [hsq, hYu, hYw, hYz] at hq
      unfold corrQ
      linarith
  · rintro ⟨hzero, a, b, c, hc, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨e1, e2, e3⟩ := he
    let A : Matrix V V ℝ := fun i j =>
      if (i = u ∧ j = w) ∨ (i = w ∧ j = u) then a
      else if (i = u ∧ j = z) ∨ (i = z ∧ j = u) then b
      else if (i = w ∧ j = z) ∨ (i = z ∧ j = w) then c else 0
    have hsym : ∀ i j, A i j = A j i := by
      intro i j
      have e1 : ((j = u ∧ i = w) ∨ (j = w ∧ i = u)) ↔ ((i = u ∧ j = w) ∨ (i = w ∧ j = u)) :=
        ⟨fun h => h.symm.imp And.symm And.symm, fun h => h.symm.imp And.symm And.symm⟩
      have e2 : ((j = u ∧ i = z) ∨ (j = z ∧ i = u)) ↔ ((i = u ∧ j = z) ∨ (i = z ∧ j = u)) :=
        ⟨fun h => h.symm.imp And.symm And.symm, fun h => h.symm.imp And.symm And.symm⟩
      have e3 : ((j = w ∧ i = z) ∨ (j = z ∧ i = w)) ↔ ((i = w ∧ j = z) ∨ (i = z ∧ j = w)) :=
        ⟨fun h => h.symm.imp And.symm And.symm, fun h => h.symm.imp And.symm And.symm⟩
      simp only [A, e1, e2, e3]
    have hdiag : ∀ i, A i i = 0 := by
      intro i
      have h1 : ¬ ((i = u ∧ i = w) ∨ (i = w ∧ i = u)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact huw' rfl
      have h2 : ¬ ((i = u ∧ i = z) ∨ (i = z ∧ i = u)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact huz' rfl
      have h3 : ¬ ((i = w ∧ i = z) ∨ (i = z ∧ i = w)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hwz' rfl
      simp only [A, if_neg h1, if_neg h2, if_neg h3]
    have hsupp : ∀ i j, A i j ≠ 0 →
        i ∈ ({u, w, z} : Finset V) ∧ j ∈ ({u, w, z} : Finset V) := by
      intro i j h
      simp only [A] at h
      split_ifs at h with h1 h2 h3
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · exact absurd rfl h
    have hAuw : A u w = a := by simp [A, huw', huz', hwz', huw'.symm, huz'.symm, hwz'.symm]
    have hAuz : A u z = b := by simp [A, huw', huz', hwz', huw'.symm, huz'.symm, hwz'.symm]
    have hAwz : A w z = c := by simp [A, huw', huz', hwz', huw'.symm, huz'.symm, hwz'.symm]
    refine ⟨A, ⟨IsHermitian.ext fun i j => by simp [hsym j i], ?_, fun i j h => ?_⟩, hsupp,
      fun i j h => ?_⟩
    · rw [posSemidef_iff_quad]
      refine ⟨IsHermitian.ext fun i j => ?_, fun y => ?_⟩
      · simp only [Matrix.add_apply, one_apply, star_trivial, hsym j i]
        by_cases h : i = j
        · subst h; rfl
        · simp [h, Ne.symm h]
      rw [quad_one_add, quad_three huw' huz' hwz' hsym hdiag hsupp, hAuw, hAuz, hAwz]
      have h1 := hc (y u) (y w) (y z)
      unfold corrQ at h1
      have h2 : y u ^ 2 + y w ^ 2 + y z ^ 2 ≤ ∑ v, y v ^ 2 := by
        have h := Finset.sum_le_univ_sum_of_nonneg (s := ({u, w, z} : Finset V))
          (f := fun i => y i ^ 2) (fun i => sq_nonneg _)
        rw [Finset.sum_insert (by simp [huw', huz']), Finset.sum_insert (by simp [hwz']),
          Finset.sum_singleton] at h
        linarith
      linarith
    · by_contra hne
      obtain ⟨hi, hj⟩ := hsupp i j hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        first | exact hne (hdiag _) | exact h huw | exact h huw.symm | exact h huz |
          exact h huz.symm | exact h hwz | exact h hwz.symm
    · by_cases hT : i ∈ ({u, w, z} : Finset V) ∧ j ∈ ({u, w, z} : Finset V)
      · obtain ⟨hi, hj⟩ := hT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        have hij := G.ne_of_adj h
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hij
          | skip
        · rw [hAuw, hpow, e1]
        · rw [hAuz, hpow, e2]
        · rw [hsym, hAuw, hpow, ← e1]; exact congrArg x (Subtype.ext Sym2.eq_swap)
        · rw [hAwz, hpow, e3]
        · rw [hsym, hAuz, hpow, ← e2]; exact congrArg x (Subtype.ext Sym2.eq_swap)
        · rw [hsym, hAwz, hpow, ← e3]; exact congrArg x (Subtype.ext Sym2.eq_swap)
      · rw [hzero i j h hT]
        have : A i j = 0 := by by_contra hne; exact hT (hsupp i j hne)
        rw [this, abs_zero, Real.zero_rpow (by norm_num)]

/-- **The local squared image of a triangle is convex** (Proposition 2.2). -/
theorem convex_localImage_triangle {G : SimpleGraph V} {u w z : V} (huw : G.Adj u w)
    (huz : G.Adj u z) (hwz : G.Adj w z) : Convex ℝ (localImage G 2 {u, w, z}) := by
  intro x hx y hy a b ha hb hab
  rw [mem_localImage_triangle_iff huw huz hwz] at hx hy ⊢
  refine ⟨fun i j h hij => ?_, ?_⟩
  · simp [hx.1 i j h hij, hy.1 i j h hij]
  · have := convex_sqTri hx.2 hy.2 ha hb hab
    simpa [Prod.smul_mk, Prod.mk_add_mk] using this

end PSDPowered
