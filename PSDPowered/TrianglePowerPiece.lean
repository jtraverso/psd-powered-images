/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.TrianglePower
public import PSDPowered.TrianglePiece
public import PSDPowered.ConvexityRows

/-!
# Triangles inside a graph for `1 < r ≤ 2`, and Theorem 4.1, row `1 < r ≤ 2`

For a triangle `u, w, z` of `G` and `r > 0`, the local powered image `localImage G r {u, w, z}`
consists of the edge vectors vanishing off the triangle whose three triangle coordinates lie in
`Q_r(K₃) = powTri r` (`PSDPowered.mem_localImage_triangle_pow_iff`). By Lemma 4.2
(`PSDPowered.convex_powTri`) it is convex for `1 < r ≤ 2`
(`PSDPowered.convex_localImage_triangle_pow`), which discharges the hypothesis of
`PSDPowered.convex_powerImage_of_starsAndTriangles`.

Main statement: `PSDPowered.convex_powerImage_iff_of_one_lt` (**Theorem 4.1, row `1 < r ≤ 2`**):
`Q_r(G)` is convex iff `G` is a disjoint union of stars and triangles.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Membership in the local powered image of a triangle, any `r > 0`. -/
theorem mem_localImage_triangle_pow_iff {G : SimpleGraph V} {r : ℝ} (hr : 0 < r) {u w z : V}
    (huw : G.Adj u w) (huz : G.Adj u z) (hwz : G.Adj w z) (x : G.edgeSet → ℝ) :
    x ∈ localImage G r {u, w, z} ↔
      (∀ i j (h : G.Adj i j), ¬ (i ∈ ({u, w, z} : Finset V) ∧ j ∈ ({u, w, z} : Finset V)) →
        x ⟨s(i, j), G.mem_edgeSet.2 h⟩ = 0) ∧
      (x ⟨s(u, w), G.mem_edgeSet.2 huw⟩, x ⟨s(u, z), G.mem_edgeSet.2 huz⟩,
        x ⟨s(w, z), G.mem_edgeSet.2 hwz⟩) ∈ powTri r := by
  have huw' := G.ne_of_adj huw
  have huz' := G.ne_of_adj huz
  have hwz' := G.ne_of_adj hwz
  constructor
  · rintro ⟨A, hA, hAS, hx⟩
    have hsym : ∀ i j, A i j = A j i := fun i j => by simpa using (hA.1.apply i j).symm
    have hdiag : ∀ i, A i i = 0 := fun i => hA.2.2 i i (G.loopless.irrefl i)
    refine ⟨fun i j h hij => ?_, ?_⟩
    · rw [hx i j h]
      have : A i j = 0 := by
        by_contra hne; exact hij (hAS i j hne)
      rw [this, abs_zero, Real.zero_rpow hr.ne']
    · rw [hx u w huw, hx u z huz, hx w z hwz]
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
        · rw [hAuw, e1]
        · rw [hAuz, e2]
        · rw [hsym, hAuw, ← e1]; exact congrArg x (Subtype.ext Sym2.eq_swap)
        · rw [hAwz, e3]
        · rw [hsym, hAuz, ← e2]; exact congrArg x (Subtype.ext Sym2.eq_swap)
        · rw [hsym, hAwz, ← e3]; exact congrArg x (Subtype.ext Sym2.eq_swap)
      · rw [hzero i j h hT]
        have : A i j = 0 := by by_contra hne; exact hT (hsupp i j hne)
        rw [this, abs_zero, Real.zero_rpow hr.ne']

/-- **The local powered image of a triangle is convex for `1 < r ≤ 2`** (Lemma 4.2). -/
theorem convex_localImage_triangle_pow {G : SimpleGraph V} {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    {u w z : V} (huw : G.Adj u w) (huz : G.Adj u z) (hwz : G.Adj w z) :
    Convex ℝ (localImage G r {u, w, z}) := by
  have hr0 : 0 < r := by linarith
  intro x hx y hy a b ha hb hab
  rw [mem_localImage_triangle_pow_iff hr0 huw huz hwz] at hx hy ⊢
  refine ⟨fun i j h hij => ?_, ?_⟩
  · simp [hx.1 i j h hij, hy.1 i j h hij]
  · have := convex_powTri hr1 hr2 hx.2 hy.2 ha hb hab
    simpa [Prod.smul_mk, Prod.mk_add_mk] using this

/-- **Theorem 4.1, row `1 < r ≤ 2`.** `Q_r(G)` is convex iff `G` is a disjoint union of stars
and triangles. -/
theorem convex_powerImage_iff_of_one_lt (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℝ}
    (hr1 : 1 < r) (hr2 : r ≤ 2) :
    Convex ℝ (powerImage G r) ↔ StarsAndTriangles G :=
  ⟨starsAndTriangles_of_convex G hr1 hr2,
    convex_powerImage_of_starsAndTriangles G (by linarith) hr2
      (fun _ _ _ huw huz hwz => convex_localImage_triangle_pow hr1 hr2 huw huz hwz)⟩

end PSDPowered
