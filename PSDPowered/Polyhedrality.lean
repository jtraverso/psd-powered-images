/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.PolyStar

/-!
# Polyhedrality for every positive exponent (Paper III, Theorem 3.1 and Corollary 3.2)

The remaining case: for `r ≥ 2` a triangle makes `H_r(G)` non-polyhedral. With apex `a` and
base `b, c`, the objective `x_ab + x_ac - x_bc / 2` is at most `3/2` on `Q_r(G)`, with
equality only when the three triangle coordinates equal one (concavity of
`d ↦ 1 - (1 - d)^{r/2}` and the inequality `x_ab^{2/r} + x_ac^{2/r} ≤ 1 + x_bc^{1/r}`). On a
polytope this unique-maximizer face would survive a small perturbation of the objective, but the
planar configurations `g_c(t) = 2((1+t)/2)^{r/2} - c t^r` beat the value at `t = 1` for every
`c > 1/2`, since `g_c'(1) = r(1/2 - c) < 0`.

* `PSDPowered.tri_scalar`: the scalar inequality and its equality case.
* `PSDPowered.not_isPolytope_powerHull_of_triangle`.
* `PSDPowered.isPolytope_powerHull_iff`: **Theorem 3.1.**
* `PSDPowered.isPolytope_powerHull_iff_eq_matchingPolytope`: **Corollary 3.2.**
-/

@[expose] public section

noncomputable section

open Matrix Filter Topology
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Scalar facts -/

/-- `α² + β² ≤ 1 + |τ|` from the determinant inequality when `|τ| < 1`. -/
theorem sq_add_sq_le_of_det {α β τ : ℝ} (hdet : α ^ 2 + β ^ 2 + τ ^ 2 - 2 * α * β * τ ≤ 1)
    (hτ : |τ| < 1) : α ^ 2 + β ^ 2 ≤ 1 + |τ| := by
  set t := |τ| with ht
  set m := |α * β| with hm
  have ht0 : 0 ≤ t := abs_nonneg _
  have hm0 : 0 ≤ m := abs_nonneg _
  have hτ2 : τ ^ 2 = t ^ 2 := (sq_abs τ).symm
  have h1 : α * β * τ ≤ m * t := by
    rw [hm, ht, ← abs_mul]; exact le_abs_self _
  have h2 : 2 * m ≤ α ^ 2 + β ^ 2 := by
    rw [hm, abs_mul]
    nlinarith [sq_nonneg (|α| - |β|), sq_abs α, sq_abs β]
  have h3 : α ^ 2 + β ^ 2 ≤ 1 - t ^ 2 + 2 * m * t := by nlinarith
  have h4 : 2 * m ≤ 1 + t := by
    have : 2 * m * (1 - t) ≤ (1 - t) * (1 + t) := by nlinarith
    have hpos : 0 < 1 - t := by linarith
    nlinarith
  nlinarith

/-- Convexity of `y ↦ y^p` between `1` and `1 - m`. -/
theorem rpow_one_sub_le {p m d : ℝ} (hp : 1 ≤ p) (hm0 : 0 < m) (hm1 : m ≤ 1) (hd0 : 0 ≤ d)
    (hdm : d ≤ m) : (1 - d) ^ p ≤ (1 - d / m) + d / m * (1 - m) ^ p := by
  have hconv := (convexOn_rpow hp).2 (Set.mem_Ici.2 zero_le_one)
    (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ 1 - m)) (by
      rw [sub_nonneg, div_le_one hm0]; exact hdm) (div_nonneg hd0 hm0.le)
    (by ring : 1 - d / m + d / m = 1)
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at hconv
  have e : 1 - d / m + d / m * (1 - m) = 1 - d := by field_simp; ring
  rw [e] at hconv
  exact hconv

/-- **The triangle inequality behind Theorem 3.1** (with `A = x_ab^{2/r}`, `B = x_ac^{2/r}`,
`t = x_bc^{1/r}`, `p = r/2`). -/
theorem tri_scalar {A B t p : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hAB : A + B ≤ 1 + t) (hp : 1 ≤ p) :
    A ^ p + B ^ p - (t ^ 2) ^ p / 2 ≤ 3 / 2 ∧
      (A ^ p + B ^ p - (t ^ 2) ^ p / 2 = 3 / 2 → A = 1 ∧ B = 1 ∧ t = 1) := by
  have hp0 : 0 < p := by linarith
  have hAp : A ^ p ≤ 1 := Real.rpow_le_one hA0 hA1 hp0.le
  have hBp : B ^ p ≤ 1 := Real.rpow_le_one hB0 hB1 hp0.le
  have hTp0 : 0 ≤ (t ^ 2) ^ p := Real.rpow_nonneg (sq_nonneg t) p
  rcases eq_or_lt_of_le ht1 with ht | ht
  · subst ht
    simp only [one_pow, Real.one_rpow]
    refine ⟨by linarith, fun h => ?_⟩
    have hA : A ^ p = 1 := by linarith
    have hB : B ^ p = 1 := by linarith
    refine ⟨?_, ?_, trivial⟩
    · by_contra hne
      have := Real.rpow_lt_one hA0 (lt_of_le_of_ne hA1 hne) hp0
      linarith
    · by_contra hne
      have := Real.rpow_lt_one hB0 (lt_of_le_of_ne hB1 hne) hp0
      linarith
  · -- strict inequality when `t < 1`
    suffices hlt : A ^ p + B ^ p - (t ^ 2) ^ p / 2 < 3 / 2 from
      ⟨hlt.le, fun h => absurd h hlt.ne⟩
    set dA := 1 - A
    set dB := 1 - B
    set m := min 1 (dA + dB) with hmdef
    have hsum : 1 - t ≤ dA + dB := by simp only [dA, dB]; linarith
    have hm0 : 0 < m := lt_min one_pos (by linarith)
    have hm1 : m ≤ 1 := min_le_left _ _
    have hdA : dA ≤ m := le_min (by simp only [dA]; linarith) (by simp only [dB] at *; linarith)
    have hdB : dB ≤ m := le_min (by simp only [dB]; linarith) (by simp only [dA] at *; linarith)
    have hA' := rpow_one_sub_le hp hm0 hm1 (by simp only [dA]; linarith) hdA
    have hB' := rpow_one_sub_le hp hm0 hm1 (by simp only [dB]; linarith) hdB
    simp only [dA, dB, sub_sub_cancel] at hA' hB'
    have hmle : 1 ≤ (dA + dB) / m := by rw [le_div_iff₀ hm0, one_mul]; exact min_le_right _ _
    have hpm : (1 - m) ^ p ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hp0.le
    have claim1 : A ^ p + B ^ p ≤ 1 + (1 - m) ^ p := by
      have : A ^ p + B ^ p ≤ 2 - (dA + dB) / m * (1 - (1 - m) ^ p) := by
        have e : (1 - A) / m + (1 - B) / m = (dA + dB) / m := by rw [← add_div]
        nlinarith
      nlinarith
    have hdT : (1 - t ^ 2) / 2 < m := by
      refine lt_min (by nlinarith) ?_
      have : (1 - t ^ 2) / 2 < 1 - t := by nlinarith
      linarith
    have claim2 : (1 - m) ^ p < (1 - (1 - t ^ 2) / 2) ^ p :=
      Real.rpow_lt_rpow (by linarith) (by linarith) hp0
    have claim3 : (1 - (1 - t ^ 2) / 2) ^ p ≤ 1 / 2 + (t ^ 2) ^ p / 2 := by
      have hconv := (convexOn_rpow hp).2 (Set.mem_Ici.2 zero_le_one)
        (Set.mem_Ici.2 (sq_nonneg t)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul, Real.one_rpow, mul_one] at hconv
      rw [show (1 : ℝ) / 2 + 1 / 2 * t ^ 2 = 1 - (1 - t ^ 2) / 2 by ring] at hconv
      linarith
    linarith

/-- A function with negative derivative at `x` takes larger values just to the left of `x`. -/
theorem exists_gt_of_hasDerivAt_neg {f : ℝ → ℝ} {f' x a : ℝ} (hf : HasDerivAt f f' x)
    (h : f' < 0) (ha : a < x) : ∃ t ∈ Set.Ioo a x, f x < f t := by
  have hs := hasDerivAt_iff_tendsto_slope.1 hf
  have h1 : ∀ᶠ t in 𝓝[<] x, slope f x t < 0 :=
    (hs.eventually_lt_const h).filter_mono (nhdsLT_le_nhdsNE x)
  have h2 : ∀ᶠ t in 𝓝[<] x, t ∈ Set.Ioo a x := Ioo_mem_nhdsLT ha
  obtain ⟨t, hslope, ht⟩ := (h1.and h2).exists
  refine ⟨t, ht, ?_⟩
  rw [slope_def_field] at hslope
  have hneg : t - x < 0 := by linarith [ht.2]
  have := (div_neg_iff.1 hslope)
  rcases this with ⟨h3, -⟩ | ⟨-, h3⟩
  · linarith
  · linarith

/-! ## The triangle obstruction -/

/-- `α² + β² ≤ 1 + |τ|` for the three entries of a feasible correction on a triangle. -/
theorem triangle_entry_ineq {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : Feasible G A)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    A a b ^ 2 + A a c ^ 2 ≤ 1 + |A b c| := by
  rcases eq_or_lt_of_le (abs_entry_le_one hA b c) with h | h
  · rw [h]
    have h1 := abs_entry_le_one hA a b
    have h2 := abs_entry_le_one hA a c
    nlinarith [sq_abs (A a b), sq_abs (A a c), abs_nonneg (A a b), abs_nonneg (A a c)]
  · refine sq_add_sq_le_of_det ?_ h
    obtain ⟨w, hw⟩ := exists_gram_of_posSemidef hA.2.1
    have hdiag : ∀ k, ⟪w k, w k⟫_ℝ = 1 := by
      intro k
      rw [← hw, Matrix.add_apply, one_apply_eq, hA.2.2 k k (G.loopless.irrefl k), add_zero]
    have hoff : ∀ i j, i ≠ j → ⟪w i, w j⟫_ℝ = A i j := by
      intro i j hij; rw [← hw, Matrix.add_apply, one_apply_ne hij, zero_add]
    set α := A a b
    set β := A a c
    set τ := A b c
    have hsym : ∀ i j, A i j = A j i := fun i j => by simpa using (hA.1.apply i j).symm
    have hz := real_inner_self_nonneg
      (x := (1 - τ ^ 2) • w a - (α - β * τ) • w b - (β - α * τ) • w c)
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hdiag, hoff a b hab, hoff a c hac, hoff b c hbc, hoff b a hab.symm, hoff c a hac.symm,
      hoff c b hbc.symm, hsym b a, hsym c a, hsym c b] at hz
    have hτ2 : 0 < 1 - τ ^ 2 := by
      have := sq_abs τ; nlinarith [abs_nonneg τ]
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_pos hτ2 (by linarith : (0 : ℝ) < α ^ 2 + β ^ 2 + τ ^ 2 - 2 * α * β * τ - 1)]

theorem sym2_ne_of_ne {a b c d : V} (h1 : ¬ (a = c ∧ b = d)) (h2 : ¬ (a = d ∧ b = c)) :
    s(a, b) ≠ s(c, d) := by
  intro h; rw [Sym2.eq_iff] at h; tauto

/-- **Theorem 3.1, case `r ≥ 2`.** A triangle makes `H_r(G)` non-polyhedral. -/
theorem not_isPolytope_powerHull_of_triangle (G : SimpleGraph V) {r : ℝ} (hr : 2 ≤ r)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    ¬ IsPolytope (powerHull G r) := by
  classical
  rintro ⟨F, hFfin, hF⟩
  have hr0 : 0 < r := by linarith
  have hab' : a ≠ b := G.ne_of_adj hab
  have hac' : a ≠ c := G.ne_of_adj hac
  have hbc' : b ≠ c := G.ne_of_adj hbc
  set eab : G.edgeSet := ⟨s(a, b), G.mem_edgeSet.2 hab⟩
  set eac : G.edgeSet := ⟨s(a, c), G.mem_edgeSet.2 hac⟩
  set ebc : G.edgeSet := ⟨s(b, c), G.mem_edgeSet.2 hbc⟩
  let pr : G.edgeSet → (G.edgeSet → ℝ) →ₗ[ℝ] ℝ := fun e => LinearMap.proj e
  let φ : ℝ → (G.edgeSet → ℝ) →ₗ[ℝ] ℝ := fun κ => pr eab + pr eac - κ • pr ebc
  have hφ : ∀ κ x, φ κ x = x eab + x eac - κ * x ebc := by intro κ x; simp [φ, pr]
  have hQnn : ∀ x ∈ powerImage G r, ∀ e, 0 ≤ x e := fun x hx e =>
    (powerImage_subset_cube G hr0 hx e).1
  have hHnn : ∀ x ∈ powerHull G r, ∀ e, 0 ≤ x e := by
    intro x hx e
    have : powerHull G r ⊆ {y | 0 ≤ y e} :=
      convexHull_min (fun y hy => hQnn y hy e) (convex_halfSpace_ge (LinearMap.proj e).isLinear 0)
    exact this hx
  have hFH : ∀ f ∈ F, f ∈ powerHull G r := fun f hf => hF ▸ subset_convexHull ℝ F hf
  -- the bound at `κ = 1/2` on `Q_r(G)`, with its equality case
  have hbound : ∀ x ∈ powerImage G r, φ (1 / 2) x ≤ 3 / 2 ∧
      (φ (1 / 2) x = 3 / 2 → x ebc = 1) := by
    rintro x ⟨A, hA, hx⟩
    have e1 := hx a b hab
    have e2 := hx a c hac
    have e3 := hx b c hbc
    rw [hφ]
    change x eab + x eac - 1 / 2 * x ebc ≤ 3 / 2 ∧ (_ → x ebc = 1)
    rw [e1, e2, e3]
    have key := tri_scalar (sq_nonneg (A a b))
      (by nlinarith [abs_entry_le_one hA a b, sq_abs (A a b), abs_nonneg (A a b)])
      (sq_nonneg (A a c))
      (by nlinarith [abs_entry_le_one hA a c, sq_abs (A a c), abs_nonneg (A a c)])
      (abs_nonneg (A b c)) (abs_entry_le_one hA b c) (triangle_entry_ineq hA hab' hac' hbc')
      (by linarith : (1 : ℝ) ≤ r / 2)
    rw [PSDEdmonds.square_rpow_eq_abs_rpow, PSDEdmonds.square_rpow_eq_abs_rpow,
      PSDEdmonds.square_rpow_eq_abs_rpow, abs_abs] at key
    refine ⟨by linarith [key.1], fun h => ?_⟩
    obtain ⟨-, -, ht⟩ := key.2 (by linarith)
    rw [ht, Real.one_rpow]
  -- on `H_r(G)` and on `F`
  have hHle : ∀ x ∈ powerHull G r, φ (1 / 2) x ≤ 3 / 2 := by
    intro x hx
    have : powerHull G r ⊆ {y | φ (1 / 2) y ≤ 3 / 2} :=
      convexHull_min (fun y hy => (hbound y hy).1)
        (convex_halfSpace_le (φ (1 / 2)).isLinear _)
    exact this hx
  have hFeq : ∀ f ∈ F, φ (1 / 2) f = 3 / 2 → f ebc = 1 := by
    intro f hf hfeq
    have h := (face_aux (0 : (G.edgeSet → ℝ) →ₗ[ℝ] ℝ) (φ (1 / 2)) (3 / 2)
      (fun _ _ => le_rfl) (fun x hx _ => (hbound x hx).1) (hFH f hf) rfl).2 hfeq
    have hsub : {x | x ∈ powerImage G r ∧ (0 : (G.edgeSet → ℝ) →ₗ[ℝ] ℝ) x = 0 ∧
        φ (1 / 2) x = 3 / 2} ⊆ {y | y ebc = 1} := fun x ⟨hx, _, hφx⟩ => (hbound x hx).2 hφx
    have hconv : Convex ℝ {y : G.edgeSet → ℝ | y ebc = 1} := by
      intro y hy z hz s t _ _ hst
      simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy hz ⊢
      rw [hy, hz]; linarith
    exact convexHull_min hsub hconv h
  -- a uniform gap below `3/2` on the other generators
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ f ∈ F, φ (1 / 2) f < 3 / 2 → φ (1 / 2) f ≤ 3 / 2 - δ := by
    set F' := hFfin.toFinset.filter fun f => φ (1 / 2) f < 3 / 2
    by_cases hne : F'.Nonempty
    · obtain ⟨f0, hf0, hmin⟩ := F'.exists_min_image (fun f => 3 / 2 - φ (1 / 2) f) hne
      have hf0' := (Finset.mem_filter.1 hf0).2
      refine ⟨3 / 2 - φ (1 / 2) f0, by linarith, fun f hf hlt => ?_⟩
      have := hmin f (Finset.mem_filter.2 ⟨hFfin.mem_toFinset.2 hf, hlt⟩)
      linarith
    · refine ⟨1, one_pos, fun f hf hlt => absurd ⟨f, Finset.mem_filter.2
        ⟨hFfin.mem_toFinset.2 hf, hlt⟩⟩ hne⟩
  set ε := δ / 2 with hε
  have hε0 : 0 < ε := by positivity
  set κ := 1 / 2 + ε
  -- `φ κ ≤ 3/2 - ε` on `F`, hence on `H_r(G)`
  have hFκ : ∀ f ∈ F, φ κ f ≤ 3 / 2 - ε := by
    intro f hf
    have hdecomp : φ κ f = φ (1 / 2) f - ε * f ebc := by rw [hφ, hφ]; ring
    have hbc0 := hHnn f (hFH f hf) ebc
    rcases lt_or_eq_of_le (hHle f (hFH f hf)) with hlt | heq
    · have := hδ f hf hlt
      rw [hdecomp]; nlinarith
    · rw [hdecomp, heq, hFeq f hf heq]; ring_nf; linarith
  have hHκ : ∀ x ∈ powerHull G r, φ κ x ≤ 3 / 2 - ε := by
    intro x hx
    rw [hF] at hx
    exact convexHull_min hFκ (convex_halfSpace_le (φ κ).isLinear _) hx
  -- the planar configurations
  let gfun : ℝ → ℝ := fun t => 2 * ((1 + t) / 2) ^ (r / 2) - κ * t ^ r
  have hreal : ∀ t, 0 ≤ t → t ≤ 1 → ∃ x ∈ powerImage G r, φ κ x = gfun t := by
    intro t ht0 ht1
    set σ := Real.sqrt ((1 + t) / 2) with hσ
    have hσ2 : σ ^ 2 = (1 + t) / 2 := Real.sq_sqrt (by linarith)
    have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
    let A : Matrix V V ℝ := fun i j =>
      if s(i, j) = s(a, b) then σ else if s(i, j) = s(a, c) then σ
      else if s(i, j) = s(b, c) then t else 0
    have hAsymm : ∀ i j, A i j = A j i := by intro i j; simp only [A, Sym2.eq_swap]
    have hAsupp : ∀ i j, A i j ≠ 0 →
        i ∈ ({a, b, c} : Finset V) ∧ j ∈ ({a, b, c} : Finset V) := by
      intro i j h
      simp only [A] at h
      split_ifs at h with h1 h2 h3
      · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rw [Sym2.eq_iff] at h3; rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · exact absurd rfl h
    have hAadj : ∀ i j, ¬ G.Adj i j → A i j = 0 := by
      intro i j h
      simp only [A]
      have hne : ∀ p q, G.Adj p q → s(i, j) ≠ s(p, q) := by
        intro p q hpq he; apply h
        have : s(i, j) ∈ G.edgeSet := he ▸ G.mem_edgeSet.2 hpq
        exact G.mem_edgeSet.1 this
      rw [if_neg (hne a b hab), if_neg (hne a c hac), if_neg (hne b c hbc)]
    refine ⟨fun e => if (e : Sym2 V) = s(a, b) then σ ^ r else if (e : Sym2 V) = s(a, c)
      then σ ^ r else if (e : Sym2 V) = s(b, c) then t ^ r else 0,
      ⟨A, ⟨IsHermitian.ext fun i j => by simp only [star_trivial]; exact hAsymm j i, ?_, hAadj⟩,
        ?_⟩, ?_⟩
    · rw [posSemidef_iff_quad]
      refine ⟨IsHermitian.ext fun i j => ?_, fun y => ?_⟩
      · simp only [Matrix.add_apply, star_trivial, hAsymm j i]
        by_cases h : i = j
        · subst h; rfl
        · rw [one_apply_ne h, one_apply_ne (Ne.symm h)]
      rw [quad_one_add_support A {a, b, c} hAsupp]
      simp only [Finset.sum_insert (show a ∉ ({b, c} : Finset V) by simp [hab', hac']),
        Finset.sum_insert (show b ∉ ({c} : Finset V) by simp [hbc']), Finset.sum_singleton]
      simp [A, Sym2.eq_iff, hab', hac', hbc', hab'.symm, hac'.symm, hbc'.symm]
      have := sum_sq_three_le hab' hac' hbc' y
      nlinarith [sq_nonneg (y a + σ * y b + σ * y c), sq_nonneg (y b - y c),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) (sq_nonneg (y b - y c))]
    · intro i j h
      simp only [A]
      split_ifs <;> first
        | rw [abs_of_nonneg hσ0]
        | rw [abs_of_nonneg ht0]
        | simp [Real.zero_rpow hr0.ne']
    · rw [hφ]
      have h1 : (s(a, c) : Sym2 V) ≠ s(a, b) :=
        sym2_ne_of_ne (fun h => hbc' h.2.symm) (fun h => hab' h.1)
      have h2 : (s(b, c) : Sym2 V) ≠ s(a, b) :=
        sym2_ne_of_ne (fun h => hab' h.1.symm) (fun h => hac' h.2.symm)
      have h3 : (s(b, c) : Sym2 V) ≠ s(a, c) :=
        sym2_ne_of_ne (fun h => hab' h.1.symm) (fun h => hbc' h.1)
      simp only [eab, eac, ebc, if_pos rfl, if_neg h1, if_neg h2, if_neg h3, gfun]
      rw [← hσ2, ← Real.rpow_natCast, ← Real.rpow_mul hσ0]
      norm_num
      ring
  -- `gfun` has negative derivative at `1`
  have hderiv : HasDerivAt gfun (2 * (1 / 2 * (r / 2) * ((1 + 1) / 2) ^ (r / 2 - 1)) -
      κ * (r * 1 ^ (r - 1))) 1 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_add 1).div_const 2
    have h2 := h1.rpow_const (p := r / 2) (Or.inr (by linarith))
    have h3 := Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := r) (Or.inl one_ne_zero)
    exact (h2.const_mul 2).sub (h3.const_mul κ)
  have hneg : 2 * (1 / 2 * (r / 2) * ((1 + 1) / 2) ^ (r / 2 - 1)) - κ * (r * 1 ^ (r - 1)) < 0 := by
    have hκr : κ * r = r / 2 + ε * r := by simp only [κ]; ring
    norm_num
    nlinarith [mul_pos hε0 hr0]
  obtain ⟨t, ⟨ht0, ht1⟩, hgt⟩ := exists_gt_of_hasDerivAt_neg hderiv hneg (by norm_num : (0 : ℝ) < 1)
  obtain ⟨x, hxQ, hxφ⟩ := hreal t ht0.le ht1.le
  have hg1 : gfun 1 = 3 / 2 - ε := by
    simp only [gfun, κ]; norm_num; ring
  have := hHκ x (subset_convexHull ℝ _ hxQ)
  rw [hxφ] at this
  linarith

/-- **Theorem 3.1 (polyhedrality for every positive exponent).** `H_r(G)` is a polytope iff
`G` is triangle-free (when `r ≥ 2`) or has maximum degree at most one (when `0 < r < 2`). -/
theorem isPolytope_powerHull_iff (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℝ} (hr : 0 < r) :
    IsPolytope (powerHull G r) ↔
      if 2 ≤ r then (∀ i j k, G.Adj i j → G.Adj j k → ¬ G.Adj k i)
      else ∀ v, G.degree v ≤ 1 := by
  refine ⟨fun hP => ?_, isPolytope_powerHull_of G hr⟩
  split_ifs with h2
  · intro i j k hij hjk hki
    exact not_isPolytope_powerHull_of_triangle G h2 hij hki.symm hjk hP
  · intro v
    by_contra hdeg
    push_neg at hdeg
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hdeg
    exact not_isPolytope_powerHull_of_lt_two G hr (lt_of_not_ge h2)
      ((G.mem_neighborFinset _ _).1 ha) ((G.mem_neighborFinset _ _).1 hb) hab hP

/-- **Corollary 3.2 (polyhedral rigidity).** `H_r(G)` is a polytope iff it equals the matching
polytope `P_M(G)` (Edmonds' description, `MatchingPolytope.matchingPolytope`). -/
theorem isPolytope_powerHull_iff_eq_matchingPolytope (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℝ} (hr : 0 < r) :
    IsPolytope (powerHull G r) ↔ powerHull G r = MatchingPolytope.matchingPolytope G := by
  rw [isPolytope_powerHull_iff G hr, powerHull, ← powerVectors_eq,
    PSDEdmonds.power_convexHull_classification G r hr]
  exact Iff.rfl

end PSDPowered
