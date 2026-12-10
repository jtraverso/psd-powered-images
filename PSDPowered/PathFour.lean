/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.GramTools
public import PSDPowered.PolyStar

/-!
# The three-edge path obstruction for `1 < r ≤ 2` (Paper III, §4.1)

If `G` contains a path `a – b – c – d` on four distinct vertices (not necessarily induced), then
`Q_r(G)` is not convex for `1 < r ≤ 2`.

The witnesses are two matching vectors: `x₁ = 1_{ab} + 1_{cd}` and `x₂ = 1_{bc}`. In any
realization of `(1 - λ) x₁ + λ x₂` the three path magnitudes `α, τ, γ` satisfy
`τ² ≤ (1 - α²)(1 - γ²)` (Cauchy–Schwarz for the components of `w_b`, `w_c` orthogonal to
`w_a`, `w_d`), while `α^r = γ^r = 1 - λ` and `τ^r = λ`. Bernoulli's inequality gives
`1 - (1 - λ)^{2/r} ≤ (2/r) λ`, and for `λ = 2^{-r/(r-1)}` one has `λ^{1/r} = 2λ > (2/r) λ`.
This replaces the curvature computation (4.5)–(4.6) of the paper by an explicit chord; the
obstruction is the same section of `Q_r(P₄)`.

* `PSDPowered.pairVec`, `PSDPowered.pairVec_mem`: vectors of disjoint edges given by a vertex
  identification `f` (an edge `ij` gets `1` iff `f i = f j`).
* `PSDPowered.path_ineq`: the inequality `τ² ≤ (1 - α²)(1 - γ²)`.
* `PSDPowered.not_convex_powerImage_of_path`: **§4.1, necessity.**
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The 0/1 edge vector of a vertex identification `f`: edge `ij` gets `1` iff `f i = f j`. -/
def pairVec (G : SimpleGraph V) (f : V → V) : G.edgeSet → ℝ :=
  fun e => Sym2.lift ⟨fun i j => if f i = f j then (1 : ℝ) else 0, fun i j => by
    simp only [eq_comm]⟩ e.1

theorem pairVec_apply (G : SimpleGraph V) (f : V → V) (i j : V) (h : G.Adj i j) :
    pairVec G f ⟨s(i, j), G.mem_edgeSet.2 h⟩ = if f i = f j then 1 else 0 := by
  simp [pairVec]

/-- If `f` only identifies adjacent vertices, its pair vector lies in `Q_r(G)`. -/
theorem pairVec_mem (G : SimpleGraph V) {r : ℝ} (hr : 0 < r) (f : V → V)
    (hf : ∀ i j, i ≠ j → f i = f j → G.Adj i j) : pairVec G f ∈ powerImage G r := by
  let w : V → EuclideanSpace ℝ V := fun i => EuclideanSpace.single (f i) 1
  have hinner : ∀ i j, ⟪w i, w j⟫_ℝ = if f i = f j then 1 else 0 := by
    intro i j
    simp only [w, EuclideanSpace.inner_single_left]
    by_cases h : f i = f j
    · simp [h]
    · simp [h, Ne.symm h]
  refine mem_powerImage_of_unit G r (w := w) (fun i => by rw [hinner]; simp) ?_ ?_
  · intro i j hij hadj
    rw [hinner]
    by_cases h : f i = f j
    · exact absurd (hf i j hij h) hadj
    · simp [h]
  · intro i j h
    rw [pairVec_apply G f i j h, hinner]
    by_cases hf' : f i = f j
    · simp [hf']
    · simp [hf', Real.zero_rpow hr.ne']

/-- The path inequality: for unit vectors with `w_a ⊥ w_c`, `w_b ⊥ w_d`, `w_a ⊥ w_d`,
`⟪w_b, w_c⟫² ≤ (1 - ⟪w_a, w_b⟫²)(1 - ⟪w_c, w_d⟫²)`. -/
theorem path_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b c d : E}
    (ha : ⟪a, a⟫_ℝ = 1) (hb : ⟪b, b⟫_ℝ = 1) (hc : ⟪c, c⟫_ℝ = 1) (hd : ⟪d, d⟫_ℝ = 1)
    (hac : ⟪a, c⟫_ℝ = 0) (hbd : ⟪b, d⟫_ℝ = 0) (had : ⟪a, d⟫_ℝ = 0) :
    ⟪b, c⟫_ℝ ^ 2 ≤ (1 - ⟪a, b⟫_ℝ ^ 2) * (1 - ⟪c, d⟫_ℝ ^ 2) := by
  set α := ⟪a, b⟫_ℝ
  set γ := ⟪c, d⟫_ℝ
  have h := real_inner_mul_inner_self_le (b - α • a) (c - γ • d)
  have hpq : ⟪b - α • a, c - γ • d⟫_ℝ = ⟪b, c⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hac, hbd, had]
    ring
  have hpp : ⟪b - α • a, b - α • a⟫_ℝ = 1 - α ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      ha, hb, real_inner_comm a b]
    ring
  have hqq : ⟪c - γ • d, c - γ • d⟫_ℝ = 1 - γ ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hc, hd, real_inner_comm c d]
    ring
  rw [hpq, hpp, hqq] at h
  nlinarith [h]

/-- The scalar heart of the obstruction: for `1 < r ≤ 2` and `λ = 2^{-r/(r-1)}`,
`(1 - (1 - λ)^{2/r})² < λ^{2/r}`. -/
theorem path_scalar {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) :
    let l : ℝ := (2 : ℝ) ^ (-(r / (r - 1)))
    0 < l ∧ l < 1 ∧ (1 - (1 - l) ^ (2 / r)) ^ 2 < l ^ (2 / r) := by
  intro l
  have hr0 : 0 < r := by linarith
  have hr1' : 0 < r - 1 := by linarith
  have hl0 : 0 < l := Real.rpow_pos_of_pos (by norm_num) _
  have hl1 : l < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (neg_neg_of_pos (div_pos hr0 hr1'))
  refine ⟨hl0, hl1, ?_⟩
  -- `l ^ (1/r) = 2 l`
  have hroot : l ^ (1 / r) = 2 * l := by
    have e1 : l ^ (1 / r) = (2 : ℝ) ^ (-(1 / (r - 1))) := by
      simp only [l]
      rw [← Real.rpow_mul (by norm_num)]
      congr 1
      field_simp
    have e2 : 2 * l = (2 : ℝ) ^ (-(1 / (r - 1))) := by
      simp only [l]
      conv_lhs => rw [show (2 : ℝ) * 2 ^ (-(r / (r - 1))) =
        2 ^ (1 : ℝ) * 2 ^ (-(r / (r - 1))) by rw [Real.rpow_one]]
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      field_simp
      ring
    rw [e1, e2]
  -- Bernoulli
  have hbern : 1 - (2 / r) * l ≤ (1 - l) ^ (2 / r) := by
    have := one_add_mul_self_le_rpow_one_add (s := -l) (by linarith)
      (p := 2 / r) (by rw [le_div_iff₀ hr0]; linarith)
    simpa [sub_eq_add_neg, mul_neg] using this
  have hu1 : (1 - l) ^ (2 / r) ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith) (by positivity)
  have h2r : (2 / r) * l < 2 * l := by
    have : 2 / r < 2 := by rw [div_lt_iff₀ hr0]; linarith
    nlinarith
  have hsq : l ^ (2 / r) = (l ^ (1 / r)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
    congr 1
    push_cast
    ring
  rw [hsq, hroot]
  have h0 : 0 ≤ 1 - (1 - l) ^ (2 / r) := by linarith
  have h3 : 1 - (1 - l) ^ (2 / r) < 2 * l := by linarith
  nlinarith

/-- **Theorem 4.1, necessity for `1 < r ≤ 2`.** A path `a – b – c – d` on four distinct vertices
(not necessarily induced) makes `Q_r(G)` nonconvex. -/
theorem not_convex_powerImage_of_path (G : SimpleGraph V) {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hac : a ≠ c)
    (hbd : b ≠ d) (had : a ≠ d) : ¬ Convex ℝ (powerImage G r) := by
  intro hconv
  have hr0 : 0 < r := by linarith
  have hab' : a ≠ b := G.ne_of_adj hab
  have hbc' : b ≠ c := G.ne_of_adj hbc
  have hcd' : c ≠ d := G.ne_of_adj hcd
  -- the two matching vectors
  let f1 : V → V := fun v => if v = b then a else if v = d then c else v
  let f2 : V → V := fun v => if v = c then b else v
  have hf1 : ∀ i j, i ≠ j → f1 i = f1 j → G.Adj i j := by
    intro i j hij h
    simp only [f1] at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 <;> subst_vars <;>
      first
      | exact absurd rfl hij
      | contradiction
      | exact hab | exact hab.symm | exact hcd | exact hcd.symm
  have hf2 : ∀ i j, i ≠ j → f2 i = f2 j → G.Adj i j := by
    intro i j hij h
    simp only [f2] at h
    split_ifs at h with h1 h2 <;> subst_vars <;>
      first
      | exact absurd rfl hij
      | exact hbc | exact hbc.symm
  obtain ⟨hl0, hl1, hkey⟩ := path_scalar hr1 hr2
  set l : ℝ := (2 : ℝ) ^ (-(r / (r - 1))) with hldef
  have hmem := hconv (pairVec_mem G hr0 f1 hf1) (pairVec_mem G hr0 f2 hf2)
    (by linarith : (0 : ℝ) ≤ 1 - l) hl0.le (by ring)
  obtain ⟨A, hA, hx⟩ := hmem
  have hval : ∀ i j (h : G.Adj i j), |A i j| ^ r =
      (1 - l) * (if f1 i = f1 j then 1 else 0) + l * (if f2 i = f2 j then 1 else 0) := by
    intro i j h
    rw [← hx i j h]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [pairVec_apply G f1 i j h, pairVec_apply G f2 i j h]
  -- the vertex identifications on the relevant pairs
  have e1ab : f1 a = f1 b := by simp [f1, hab', hab'.symm, hbc', hbc'.symm, hcd', hcd'.symm, hac, hac.symm, hbd, hbd.symm, had, had.symm]
  have e1cd : f1 c = f1 d := by simp [f1, hab', hab'.symm, hbc', hbc'.symm, hcd', hcd'.symm, hac, hac.symm, hbd, hbd.symm, had, had.symm]
  have e1bc : f1 b ≠ f1 c := by simp [f1, hab', hab'.symm, hbc', hbc'.symm, hcd', hcd'.symm, hac, hac.symm, hbd, hbd.symm, had, had.symm]
  have e2ab : f2 a ≠ f2 b := by simp [f2, hab', hab'.symm, hbc', hbc'.symm, hcd', hcd'.symm, hac, hac.symm, hbd, hbd.symm, had, had.symm]
  have e2bc : f2 b = f2 c := by simp [f2, hab', hab'.symm, hbc', hbc'.symm, hcd', hcd'.symm, hac, hac.symm, hbd, hbd.symm, had, had.symm]
  have e2cd : f2 c ≠ f2 d := by simp [f2, hab', hab'.symm, hbc', hbc'.symm, hcd', hcd'.symm, hac, hac.symm, hbd, hbd.symm, had, had.symm]
  have hzero : ∀ i j, f1 i ≠ f1 j → f2 i ≠ f2 j → A i j = 0 := by
    intro i j h1 h2
    refine entry_eq_zero hr0 hA hx fun h => ?_
    rw [hx i j h, hval i j h, if_neg h1, if_neg h2]
    ring
  have hAac : A a c = 0 := hzero a c (by simp [f1, hab', hab'.symm, hbc', hbc'.symm, hcd', hcd'.symm, hac, hac.symm, hbd, hbd.symm, had, had.symm])
    (by simp [f2, hab', hab'.symm, hbc', hbc'.symm, hcd', hcd'.symm, hac, hac.symm, hbd, hbd.symm, had, had.symm])
  have hAbd : A b d = 0 := hzero b d (by simp [f1, hab', hab'.symm, hbc', hbc'.symm, hcd', hcd'.symm, hac, hac.symm, hbd, hbd.symm, had, had.symm])
    (by simp [f2, hab', hab'.symm, hbc', hbc'.symm, hcd', hcd'.symm, hac, hac.symm, hbd, hbd.symm, had, had.symm])
  have hAad : A a d = 0 := hzero a d (by simp [f1, hab', hab'.symm, hbc', hbc'.symm, hcd', hcd'.symm, hac, hac.symm, hbd, hbd.symm, had, had.symm])
    (by simp [f2, hab', hab'.symm, hbc', hbc'.symm, hcd', hcd'.symm, hac, hac.symm, hbd, hbd.symm, had, had.symm])
  obtain ⟨w, hw1, hw⟩ := exists_unit_gram hA
  have hineq := path_ineq (hw1 a) (hw1 b) (hw1 c) (hw1 d) (by rw [hw a c hac, hAac])
    (by rw [hw b d hbd, hAbd]) (by rw [hw a d had, hAad])
  rw [hw a b hab', hw b c hbc', hw c d hcd'] at hineq
  have hα : |A a b| ^ r = 1 - l := by rw [hval a b hab, if_pos e1ab, if_neg e2ab]; ring
  have hτ : |A b c| ^ r = l := by rw [hval b c hbc, if_neg e1bc, if_pos e2bc]; ring
  have hγ : |A c d| ^ r = 1 - l := by rw [hval c d hcd, if_pos e1cd, if_neg e2cd]; ring
  have hsq : ∀ t : ℝ, t ^ 2 = (|t| ^ r) ^ (2 / r) := by
    intro t; rw [rpow_rpow_two_div (abs_nonneg t) hr0, sq_abs]
  rw [hsq (A a b), hsq (A b c), hsq (A c d), hα, hτ, hγ] at hineq
  have : l ^ (2 / r) ≤ (1 - (1 - l) ^ (2 / r)) ^ 2 := by nlinarith [hineq]
  linarith

end PSDPowered
