/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.Splitting

/-!
# The block assignment identity (Paper III, Theorem 5.2)

For a tree-like list `l` of vertex sets covering the edges of `G` (for instance the blocks of `G`
listed along its block-cut forest) and `r ≥ 2`,
`H_r(G) = conv U_r(G)`, where `U_r(G)` (`PSDPowered.assignmentImage`) consists of the sums
`∑_k ι(x_k)` with `x_k` in the powered image of `G[S_k]` for pairwise disjoint `S_k ⊆ B_k`.

The powered image of `G[S]`, extended by zero to the other edges of `G`, is encoded as
`PSDPowered.localImage G r S`: the powered vectors of feasible corrections of `G` vanishing
outside `S × S`.

* `PSDPowered.sum_prod_marginal`: two-coordinate marginals of a product distribution.
* `PSDPowered.assignmentImage_subset`: `U_r(G) ⊆ Q_r(G)` (`r > 0`).
* `PSDPowered.powerImage_subset_convexHull_assignmentImage`: `Q_r(G) ⊆ conv U_r(G)` (`r ≥ 2`),
  by the random independent vertex assignment of the paper, written as an explicit finite convex
  combination over all assignments `σ : V → Option (Fin |l|)`.
* `PSDPowered.block_assignment_identity`: **Theorem 5.2.**
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Edge vectors of matrices -/

/-- The edge vector `(|M_e|^r)_e` of a matrix, symmetrized so that it is well defined on
unordered edges (for symmetric `M` it is `|M i j|^r`). -/
def powVec (G : SimpleGraph V) (r : ℝ) (M : Matrix V V ℝ) : G.edgeSet → ℝ :=
  fun e => Sym2.lift ⟨fun i j => (|M i j| ^ r + |M j i| ^ r) / 2, fun i j => by ring⟩ e.1

theorem powVec_apply (G : SimpleGraph V) (r : ℝ) {M : Matrix V V ℝ}
    (hM : ∀ i j, M i j = M j i) (i j : V) (h : G.Adj i j) :
    powVec G r M ⟨s(i, j), G.mem_edgeSet.2 h⟩ = |M i j| ^ r := by
  simp only [powVec, Sym2.lift_mk, hM j i]
  ring

theorem symm_of_isHermitian {M : Matrix V V ℝ} (hM : M.IsHermitian) (i j : V) :
    M i j = M j i := by
  have := hM.apply i j
  simpa using this.symm

/-- The powered image of `G[S]`, extended by zero to the remaining edges of `G`. -/
def localImage (G : SimpleGraph V) (r : ℝ) (S : Finset V) : Set (G.edgeSet → ℝ) :=
  {x | ∃ A : Matrix V V ℝ, Feasible G A ∧ (∀ i j, A i j ≠ 0 → i ∈ S ∧ j ∈ S) ∧
    ∀ i j (h : G.Adj i j), x ⟨s(i, j), G.mem_edgeSet.2 h⟩ = |A i j| ^ r}

/-- `U_r(G)` for a list `l` of blocks: sums over the blocks of local powered images on pairwise
disjoint selected sets `S_k ⊆ B_k`. -/
def assignmentImage (G : SimpleGraph V) (r : ℝ) (l : List (Finset V)) :
    Set (G.edgeSet → ℝ) :=
  {x | ∃ S : Fin l.length → Finset V, (∀ k, S k ⊆ blk l k) ∧
    (∀ k k', k ≠ k' → Disjoint (S k) (S k')) ∧
    ∃ y : Fin l.length → G.edgeSet → ℝ, (∀ k, y k ∈ localImage G r (S k)) ∧ x = ∑ k, y k}

/-! ## Product distributions -/

/-- Two-coordinate marginal of a product distribution on `ι → κ`. -/
theorem sum_prod_marginal {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (wt : ι → κ → ℝ) (hw : ∀ i, ∑ o, wt i o = 1) {i j : ι} (hij : i ≠ j) (a b : κ) :
    ∑ σ : ι → κ, (∏ m, wt m (σ m)) * (if σ i = a ∧ σ j = b then 1 else 0) = wt i a * wt j b := by
  let w' : ι → κ → ℝ := fun m o => wt m o * (if m = i then (if o = a then 1 else 0) else 1) *
    (if m = j then (if o = b then 1 else 0) else 1)
  have hprod : ∀ σ : ι → κ, ∏ m, w' m (σ m) =
      (∏ m, wt m (σ m)) * (if σ i = a ∧ σ j = b then 1 else 0) := by
    intro σ
    simp only [w', Finset.prod_mul_distrib]
    have h1 : ∏ m, (if m = i then (if σ m = a then (1 : ℝ) else 0) else 1) =
        if σ i = a then 1 else 0 := Fintype.prod_ite_eq' i (fun m => if σ m = a then 1 else 0)
    have h2 : ∏ m, (if m = j then (if σ m = b then (1 : ℝ) else 0) else 1) =
        if σ j = b then 1 else 0 := Fintype.prod_ite_eq' j (fun m => if σ m = b then 1 else 0)
    rw [h1, h2, mul_assoc]
    congr 1
    by_cases ha : σ i = a <;> by_cases hb : σ j = b <;> simp [ha, hb]
  have hsum : ∀ m, ∑ o, w' m o =
      (if m = i then wt i a else 1) * (if m = j then wt j b else 1) := by
    intro m
    by_cases hmi : m = i
    · subst hmi
      simp [w', hij, Finset.sum_ite_eq']
    · by_cases hmj : m = j
      · subst hmj
        simp [w', hmi, Finset.sum_ite_eq']
      · simp [w', hmi, hmj, hw m]
  calc ∑ σ : ι → κ, (∏ m, wt m (σ m)) * (if σ i = a ∧ σ j = b then 1 else 0)
      = ∑ σ : ι → κ, ∏ m, w' m (σ m) := by simp only [hprod]
    _ = ∏ m, ∑ o, w' m o := (Fintype.prod_sum w').symm
    _ = wt i a * wt j b := by
      simp only [hsum, Finset.prod_mul_distrib, Fintype.prod_ite_eq' i (fun _ => wt i a),
        Fintype.prod_ite_eq' j (fun _ => wt j b)]

/-! ## `U_r(G) ⊆ Q_r(G)` -/

theorem assignmentImage_subset (G : SimpleGraph V) {r : ℝ} (hr : 0 < r) (l : List (Finset V)) :
    assignmentImage G r l ⊆ powerImage G r := by
  classical
  rintro x ⟨S, hSB, hdisj, y, hy, rfl⟩
  choose A hA hAS hAy using hy
  refine ⟨∑ k, A k, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine IsHermitian.ext fun i j => ?_
    simp only [Matrix.sum_apply, star_trivial]
    exact Finset.sum_congr rfl fun k _ => symm_of_isHermitian (hA k).1 j i
  · rw [posSemidef_iff_quad]
    refine ⟨IsHermitian.ext fun i j => ?_, fun x => ?_⟩
    · simp only [Matrix.add_apply, Matrix.sum_apply, one_apply, star_trivial]
      congr 1
      · by_cases h : i = j <;> simp [h, eq_comm]
      · exact Finset.sum_congr rfl fun k _ => symm_of_isHermitian (hA k).1 j i
    rw [quad_one_add]
    -- each block: `∑ x A_k x ≥ -∑_{S_k} x²`
    have hblock : ∀ k, -∑ i ∈ S k, x i ^ 2 ≤ ∑ i, ∑ j, x i * A k i j * x j := by
      intro k
      let xk : V → ℝ := fun i => if i ∈ S k then x i else 0
      have hq := (posSemidef_iff_quad.1 (hA k).2.1).2 xk
      rw [quad_one_add] at hq
      have h1 : ∑ i, ∑ j, xk i * A k i j * xk j = ∑ i, ∑ j, x i * A k i j * x j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : A k i j = 0
        · simp [hij]
        · obtain ⟨hi, hj⟩ := hAS k i j hij
          simp [xk, hi, hj]
      have h2 : ∑ i, xk i ^ 2 = ∑ i ∈ S k, x i ^ 2 := by
        have : ∀ i, xk i ^ 2 = if i ∈ S k then x i ^ 2 else 0 := fun i => by
          by_cases h : i ∈ S k <;> simp [xk, h]
        simp only [this]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      linarith
    have hdis : ∑ k, ∑ i ∈ S k, x i ^ 2 ≤ ∑ i, x i ^ 2 := by
      rw [← Finset.sum_biUnion (fun k _ k' _ hkk' => hdisj k k' hkk')]
      exact Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg _)
    have : ∑ i, ∑ j, x i * (∑ k, A k) i j * x j = ∑ k, ∑ i, ∑ j, x i * A k i j * x j := by
      simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
      calc _ = ∑ i, ∑ k, ∑ j, x i * A k i j * x j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [this]
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hblock k
    simp only [Finset.sum_neg_distrib] at this
    linarith
  · intro i j hij
    simp only [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun k _ => (hA k).2.2 i j hij
  · intro i j hij
    simp only [Finset.sum_apply, Matrix.sum_apply]
    by_cases hex : ∃ k, A k i j ≠ 0
    · obtain ⟨k, hk⟩ := hex
      have honly : ∀ k', k' ≠ k → A k' i j = 0 := by
        intro k' hk'
        by_contra hne
        exact Finset.disjoint_left.1 (hdisj k' k hk') (hAS k' i j hne).1 (hAS k i j hk).1
      rw [Finset.sum_eq_single k (fun k' _ hk' => by rw [hAy k' i j hij, honly k' hk',
          abs_zero, Real.zero_rpow hr.ne']) (by simp),
        Finset.sum_eq_single k (fun k' _ hk' => honly k' hk') (by simp), hAy k i j hij]
    · push_neg at hex
      simp only [hex, Finset.sum_const_zero, abs_zero, Real.zero_rpow hr.ne', hAy _ i j hij]

/-! ## `Q_r(G) ⊆ conv U_r(G)` for `r ≥ 2` -/

section Rescale

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The local diagonal mass `d_{iB} = ‖a_B i‖²`. -/
def mass (a : ι → V → Vec V) (k : ι) (i : V) : ℝ := ⟪a k i, a k i⟫_ℝ

/-- The rescaling factor `d^{-1/r}` (zero when the mass vanishes); in the paper,
`f_{iB} / √d_{iB}`. -/
def scale (r : ℝ) (a : ι → V → Vec V) (k : ι) (i : V) : ℝ :=
  if 0 < mass a k i then mass a k i ^ (-1 / r) else 0

/-- The rescaled vectors of the vertices assigned to block `k` by `σ`. -/
def selVec (r : ℝ) (a : ι → V → Vec V) (σ : V → Option ι) (k : ι) (i : V) : Vec V :=
  if σ i = some k then scale r a k i • a k i else 0

/-- The local correction `T_B[S_B] - I` of the paper, attached to the assignment `σ`. -/
def selMat (r : ℝ) (a : ι → V → Vec V) (σ : V → Option ι) (k : ι) : Matrix V V ℝ :=
  fun i j => if i = j then 0 else ⟪selVec r a σ k i, selVec r a σ k j⟫_ℝ

theorem mass_nonneg (a : ι → V → Vec V) (k : ι) (i : V) : 0 ≤ mass a k i :=
  real_inner_self_nonneg

theorem scale_nonneg (r : ℝ) (a : ι → V → Vec V) (k : ι) (i : V) : 0 ≤ scale r a k i := by
  unfold scale; split_ifs with h
  · exact Real.rpow_nonneg h.le _
  · exact le_rfl

theorem scale_sq_mass_le {r : ℝ} (hr : 2 ≤ r) (a : ι → V → Vec V) (k : ι) (i : V)
    (h1 : mass a k i ≤ 1) : scale r a k i * scale r a k i * mass a k i ≤ 1 := by
  have hr0 : 0 < r := by linarith
  unfold scale
  split_ifs with hpos
  · rw [← Real.rpow_add hpos, ← Real.rpow_add_one hpos.ne']
    apply Real.rpow_le_one (mass_nonneg a k i) h1
    have : 2 / r ≤ 1 := by rw [div_le_one hr0]; exact hr
    have : -1 / r + -1 / r + 1 = 1 - 2 / r := by ring
    linarith
  · simp

theorem scale_rpow_mul_mass {r : ℝ} (hr : 0 < r) (a : ι → V → Vec V) (k : ι) (i : V)
    (hpos : 0 < mass a k i) : scale r a k i ^ r * mass a k i = 1 := by
  unfold scale
  rw [if_pos hpos, ← Real.rpow_mul hpos.le, show -1 / r * r = -1 by field_simp,
    Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne']

theorem selMat_symm (r : ℝ) (a : ι → V → Vec V) (σ : V → Option ι) (k : ι) (i j : V) :
    selMat r a σ k i j = selMat r a σ k j i := by
  unfold selMat
  by_cases h : i = j
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h), real_inner_comm]

theorem selVec_inner_self {r : ℝ} (hr : 2 ≤ r) (a : ι → V → Vec V) (σ : V → Option ι) (k : ι)
    (i : V) (h1 : mass a k i ≤ 1) : ⟪selVec r a σ k i, selVec r a σ k i⟫_ℝ ≤ 1 := by
  unfold selVec
  split_ifs
  · rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    exact scale_sq_mass_le hr a k i h1
  · simp

theorem one_add_selMat (r : ℝ) (a : ι → V → Vec V) (σ : V → Option ι) (k : ι) :
    (1 : Matrix V V ℝ) + selMat r a σ k =
      gram (selVec r a σ k) + diagonal (fun i => 1 - ⟪selVec r a σ k i, selVec r a σ k i⟫_ℝ) := by
  ext i j
  rw [Matrix.add_apply, Matrix.add_apply]
  by_cases h : i = j
  · subst h; simp [selMat, gram]
  · rw [one_apply_ne h, diagonal_apply_ne _ h]
    simp [selMat, gram, h]

theorem selMat_apply_of_ne (r : ℝ) (a : ι → V → Vec V) (σ : V → Option ι) (k : ι) {i j : V}
    (hij : i ≠ j) : selMat r a σ k i j =
      if σ i = some k ∧ σ j = some k then
        scale r a k i * scale r a k j * ⟪a k i, a k j⟫_ℝ else 0 := by
  unfold selMat selVec
  rw [if_neg hij]
  by_cases hi : σ i = some k <;> by_cases hj : σ j = some k <;>
    simp [hi, hj, real_inner_smul_left, real_inner_smul_right, mul_assoc] <;> ring

theorem selMat_posSemidef {r : ℝ} (hr : 2 ≤ r) (a : ι → V → Vec V) (σ : V → Option ι) (k : ι)
    (h1 : ∀ i, mass a k i ≤ 1) : ((1 : Matrix V V ℝ) + selMat r a σ k).PosSemidef := by
  rw [one_add_selMat]
  exact posSemidef_add_diagonal (gram_posSemidef _)
    (fun i => by linarith [selVec_inner_self hr a σ k i (h1 i)])

theorem selMat_isHermitian (r : ℝ) (a : ι → V → Vec V) (σ : V → Option ι) (k : ι) :
    (selMat r a σ k).IsHermitian :=
  IsHermitian.ext fun i j => by simp only [star_trivial]; exact selMat_symm r a σ k j i

theorem selMat_ne_zero {r : ℝ} {a : ι → V → Vec V} {σ : V → Option ι} {k : ι} {i j : V}
    (h : selMat r a σ k i j ≠ 0) :
    i ≠ j ∧ σ i = some k ∧ σ j = some k ∧ a k i ≠ 0 ∧ a k j ≠ 0 := by
  by_cases hij : i = j
  · subst hij; simp [selMat] at h
  rw [selMat_apply_of_ne r a σ k hij] at h
  split_ifs at h with hσ
  · refine ⟨hij, hσ.1, hσ.2, ?_, ?_⟩
    · rintro h0; simp [h0] at h
    · rintro h0; simp [h0] at h
  · exact absurd rfl h

/-- The power of a rescaled entry, weighted by the two masses, recovers the original power. -/
theorem mass_mul_mass_mul_rpow {r : ℝ} (hr : 0 < r) (a : ι → V → Vec V) (k : ι) (i j : V) :
    |scale r a k i * scale r a k j * ⟪a k i, a k j⟫_ℝ| ^ r * (mass a k i * mass a k j) =
      |⟪a k i, a k j⟫_ℝ| ^ r := by
  by_cases hdi : 0 < mass a k i
  · by_cases hdj : 0 < mass a k j
    · rw [abs_mul, abs_mul, Real.mul_rpow (by positivity) (abs_nonneg _),
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_nonneg (scale_nonneg _ _ _ _),
        abs_of_nonneg (scale_nonneg _ _ _ _)]
      have h1 := scale_rpow_mul_mass hr a k i hdi
      have h2 := scale_rpow_mul_mass hr a k j hdj
      calc scale r a k i ^ r * scale r a k j ^ r * |⟪a k i, a k j⟫_ℝ| ^ r *
            (mass a k i * mass a k j)
          = (scale r a k i ^ r * mass a k i) * (scale r a k j ^ r * mass a k j) *
              |⟪a k i, a k j⟫_ℝ| ^ r := by ring
        _ = _ := by rw [h1, h2, one_mul, one_mul]
    · have : mass a k j = 0 := le_antisymm (not_lt.1 hdj) (mass_nonneg _ _ _)
      have haj : a k j = 0 := inner_self_eq_zero.1 this
      simp [haj, Real.zero_rpow hr.ne']
  · have : mass a k i = 0 := le_antisymm (not_lt.1 hdi) (mass_nonneg _ _ _)
    have hai : a k i = 0 := inner_self_eq_zero.1 this
    simp [hai, Real.zero_rpow hr.ne']

end Rescale

/-- Data extracted from a feasible correction by the PSD splitting (Lemma 5.1). -/
theorem split_feasible (G : SimpleGraph V) (l : List (Finset V)) (hl : TreeLike l)
    (hcov : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B) {A : Matrix V V ℝ}
    (hA : Feasible G A) :
    ∃ (D : V → Vec V) (a : Fin l.length → V → Vec V),
      (∀ (k : Fin l.length) i, i ∉ blk l k → a k i = 0) ∧
      (∀ i, ⟪D i, D i⟫_ℝ + ∑ k, mass a k i = 1) ∧
      (∀ k : Fin l.length, ∀ i j, i ≠ j → i ∈ blk l k → j ∈ blk l k →
        A i j = ⟪a k i, a k j⟫_ℝ) := by
  obtain ⟨hAh, hApsd, hAs⟩ := hA
  obtain ⟨w, hw⟩ := exists_gram_of_posSemidef hApsd
  have horth : ∀ i j, i ≠ j → (∀ B ∈ l, ¬ (i ∈ B ∧ j ∈ B)) → ⟪w i, w j⟫_ℝ = 0 := by
    intro i j hij hnot
    rw [← hw, Matrix.add_apply, one_apply_ne hij, zero_add]
    refine hAs i j fun hadj => ?_
    obtain ⟨B, hB, hiB, hjB⟩ := hcov i j hadj
    exact hnot B hB ⟨hiB, hjB⟩
  obtain ⟨D, a, ha, hD, hrep⟩ := split_treeLike l hl w horth
  refine ⟨D, fun k => a k, fun k i hi => ha k i hi, ?_, ?_⟩
  · intro i
    have := hrep i i
    rw [← hw, Matrix.add_apply, one_apply_eq, hAs i i (G.loopless.irrefl i), add_zero] at this
    rw [this]
    simp only [mass]
    rw [Fin.sum_univ_eq_sum_range (fun k => ⟪a k i, a k i⟫_ℝ)]
  · intro k i j hij hik hjk
    have h1 : A i j = ⟪w i, w j⟫_ℝ := by rw [← hw, Matrix.add_apply, one_apply_ne hij, zero_add]
    rw [h1, hrep, hD i j hij, zero_add, Finset.sum_eq_single (k : ℕ)]
    · intro m hm hmk
      by_cases hi : i ∈ blk l m
      · by_cases hj : j ∈ blk l m
        · exfalso
          have hcard := treeLike_inter_card_le_one hl (Finset.mem_range.1 hm) k.2 hmk
          exact hij (Finset.card_le_one.1 hcard i (Finset.mem_inter.2 ⟨hi, hik⟩) j
            (Finset.mem_inter.2 ⟨hj, hjk⟩))
        · rw [ha m j hj, inner_zero_right]
      · rw [ha m i hi, inner_zero_left]
    · intro h; exact absurd (Finset.mem_range.2 k.2) h

theorem powerImage_subset_convexHull_assignmentImage (G : SimpleGraph V) {r : ℝ} (hr : 2 ≤ r)
    (l : List (Finset V)) (hl : TreeLike l)
    (hcov : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B) :
    powerImage G r ⊆ convexHull ℝ (assignmentImage G r l) := by
  classical
  have hr0 : 0 < r := by linarith
  rintro x ⟨A, hA, hx⟩
  obtain ⟨D, a, ha, hmass, hsingle⟩ := split_feasible G l hl hcov hA
  have hAs := hA.2.2
  have hd1 : ∀ k i, mass a k i ≤ 1 := by
    intro k i
    have h := hmass i
    have : mass a k i ≤ ∑ k, mass a k i :=
      Finset.single_le_sum (fun k _ => mass_nonneg a k i) (Finset.mem_univ k)
    have := real_inner_self_nonneg (x := D i)
    linarith
  -- assignment weights
  let wt : V → Option (Fin l.length) → ℝ := fun i o =>
    Option.casesOn o ⟪D i, D i⟫_ℝ (fun k => mass a k i)
  have hwt0 : ∀ i o, 0 ≤ wt i o := by
    intro i o; cases o with
    | none => exact real_inner_self_nonneg
    | some k => exact mass_nonneg a k i
  have hwt1 : ∀ i, ∑ o, wt i o = 1 := by
    intro i; rw [Fintype.sum_option]; exact hmass i
  let S : (V → Option (Fin l.length)) → Fin l.length → Finset V := fun σ k =>
    (blk l k).filter (fun i => σ i = some k)
  have hTS : ∀ σ k i j, selMat r a σ k i j ≠ 0 → i ∈ S σ k ∧ j ∈ S σ k := by
    intro σ k i j hT
    obtain ⟨-, hσi, hσj, hai, haj⟩ := selMat_ne_zero hT
    exact ⟨Finset.mem_filter.2 ⟨by_contra fun h => hai (ha k i h), hσi⟩,
      Finset.mem_filter.2 ⟨by_contra fun h => haj (ha k j h), hσj⟩⟩
  have hTfeas : ∀ σ k, Feasible G (selMat r a σ k) := by
    intro σ k
    refine ⟨selMat_isHermitian r a σ k, selMat_posSemidef hr a σ k (hd1 k), ?_⟩
    intro i j hnadj
    by_contra hT
    obtain ⟨hij, -, -, hai, haj⟩ := selMat_ne_zero hT
    have hik : i ∈ blk l k := by_contra fun h => hai (ha k i h)
    have hjk : j ∈ blk l k := by_contra fun h => haj (ha k j h)
    apply hT
    rw [selMat_apply_of_ne r a σ k hij, ← hsingle k i j hij hik hjk, hAs i j hnadj]
    simp
  let z : (V → Option (Fin l.length)) → G.edgeSet → ℝ := fun σ =>
    ∑ k, powVec G r (selMat r a σ k)
  have hzU : ∀ σ, z σ ∈ assignmentImage G r l := by
    intro σ
    refine ⟨S σ, fun k => Finset.filter_subset _ _, ?_, fun k => powVec G r (selMat r a σ k),
      ?_, rfl⟩
    · intro k k' hkk'
      refine Finset.disjoint_left.2 fun i hi hi' => hkk' ?_
      have h1 := (Finset.mem_filter.1 hi).2
      have h2 := (Finset.mem_filter.1 hi').2
      rw [h1] at h2
      exact Option.some_injective _ h2
    · intro k
      exact ⟨selMat r a σ k, hTfeas σ k, hTS σ k,
        fun i j h => powVec_apply G r (selMat_symm r a σ k) i j h⟩
  let p : (V → Option (Fin l.length)) → ℝ := fun σ => ∏ i, wt i (σ i)
  have hp0 : ∀ σ, 0 ≤ p σ := fun σ => Finset.prod_nonneg fun i _ => hwt0 i (σ i)
  have hp1 : ∑ σ, p σ = 1 := by
    simp only [p]
    rw [← Fintype.prod_sum]
    simp [hwt1]
  have hxeq : x = ∑ σ, p σ • z σ := by
    refine edge_funext fun i j hij => ?_
    rw [hx i j hij]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, z]
    have hij' : i ≠ j := G.ne_of_adj hij
    obtain ⟨B, hB, hiB, hjB⟩ := hcov i j hij
    obtain ⟨k0n, hk0n, rfl⟩ := exists_blk_of_mem hB
    let k0 : Fin l.length := ⟨k0n, hk0n⟩
    have hiB' : i ∈ blk l k0 := hiB
    have hjB' : j ∈ blk l k0 := hjB
    have hother : ∀ k : Fin l.length, k ≠ k0 → ⟪a k i, a k j⟫_ℝ = 0 := by
      intro k hk
      by_cases hi : i ∈ blk l k
      · by_cases hj : j ∈ blk l k
        · exfalso
          have hcard := treeLike_inter_card_le_one hl k.2 k0.2 (fun h => hk (Fin.ext h))
          exact hij' (Finset.card_le_one.1 hcard i (Finset.mem_inter.2 ⟨hi, hiB'⟩) j
            (Finset.mem_inter.2 ⟨hj, hjB'⟩))
        · rw [ha k j hj, inner_zero_right]
      · rw [ha k i hi, inner_zero_left]
    set c := |scale r a k0 i * scale r a k0 j * ⟪a k0 i, a k0 j⟫_ℝ| ^ r with hc
    have hzij : ∀ σ, ∑ k, powVec G r (selMat r a σ k) ⟨s(i, j), G.mem_edgeSet.2 hij⟩ =
        c * (if σ i = some k0 ∧ σ j = some k0 then 1 else 0) := by
      intro σ
      simp only [powVec_apply G r (selMat_symm r a σ _) i j hij]
      rw [Finset.sum_eq_single k0]
      · rw [selMat_apply_of_ne r a σ k0 hij']
        split_ifs <;> simp [hc, Real.zero_rpow hr0.ne']
      · intro k _ hk
        rw [selMat_apply_of_ne r a σ k hij', hother k hk]
        split_ifs <;> simp [Real.zero_rpow hr0.ne']
      · simp
    simp only [hzij]
    have hmarg := sum_prod_marginal wt hwt1 hij' (some k0) (some k0)
    calc |A i j| ^ r = c * (wt i (some k0) * wt j (some k0)) := by
          rw [hsingle k0 i j hij' hiB' hjB', hc]
          exact (mass_mul_mass_mul_rpow hr0 a k0 i j).symm
      _ = ∑ σ, p σ * (c * (if σ i = some k0 ∧ σ j = some k0 then 1 else 0)) := by
          rw [← hmarg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          ring
  rw [hxeq]
  exact (convex_convexHull ℝ _).sum_mem (fun σ _ => hp0 σ) hp1
    (fun σ _ => subset_convexHull ℝ _ (hzU σ))

/-- **Theorem 5.2 (block assignment identity).** Let `l` be a tree-like list of vertex sets such
that every edge of `G` lies in some member of `l` (e.g. the blocks of `G` in a leaf-first order
of its block-cut forest). For `r ≥ 2`, `H_r(G) = conv U_r(G)`. -/
theorem block_assignment_identity (G : SimpleGraph V) {r : ℝ} (hr : 2 ≤ r)
    (l : List (Finset V)) (hl : TreeLike l)
    (hcov : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B) :
    powerHull G r = convexHull ℝ (assignmentImage G r l) := by
  apply le_antisymm
  · exact convexHull_min (powerImage_subset_convexHull_assignmentImage G hr l hl hcov)
      (convex_convexHull ℝ _)
  · exact convexHull_mono (assignmentImage_subset G (by linarith) l)

end PSDPowered
