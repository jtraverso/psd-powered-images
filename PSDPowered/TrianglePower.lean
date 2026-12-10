/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.TriangleTwo

/-!
# Lemma 4.2: the powered triangle `Q_r(K₃)` is convex for `1 < r ≤ 2`

Paper III, §4.1. Write `θ_r(x) = arccos (x^(1/r))` (`PSDPowered.triAng`) for the angle of a
powered coordinate `x ∈ [0, 1]`. Three nonnegative correlations `cos α, cos β, cos γ` (angles
in `[0, π/2]`) form a positive semidefinite correlation matrix iff the angles satisfy the three
triangle inequalities (`PSDPowered.corrDet_cos_nonneg_iff`, from the factorization
`det = (cos γ - cos (α + β)) (cos (α - β) - cos γ)`). Since every signing has determinant at most
that of the all-positive signing, `Q_r(K₃)` (`PSDPowered.powTri`) is the set of points of the unit
cube satisfying the three angle inequalities (`PSDPowered.mem_powTri_iff`). The inequality
`θ_r z ≤ θ_r x + θ_r y` is `z ≥ L_r(x, y)`, where (4.3)
`L_r(x, y) = (max (cos (θ_r x + θ_r y)) 0)^r` (`PSDPowered.triLow`).

The heart of the lemma is the convexity of `L_r` on `[0, 1]²` (`PSDPowered.triLow_convex`). Along a
segment `t ↦ (x(t), y(t))`, with `A = θ_r ∘ x`, `B = θ_r ∘ y`, `u = A'`, `v = B'`, the derivative
of `L_r` is `Φ = -r h_r(A + B) (u + v)` with `h_r(s) = (max (cos s) 0)^(r-1) sin s`; on the open
set `A + B < π/2` its derivative is `r h_r(A + B) [k(A) u² + k(B) v² - k(A + B)(u + v)²]` with
`k(s) = cot s - (r - 1) tan s` (formula (4.4)). The bracket is nonnegative
(`PSDPowered.triK_bracket`): `k = (2 - r) cot + 2 (r - 1) cot(2 ·)`, and both
`cot X u² + cot Y v² - cot(X + Y)(u + v)²` (for `sin X, sin Y, sin (X + Y) > 0`) are nonnegative
(`PSDPowered.cot_form`; this replaces the paper's interpolation between the endpoint exponents
`r = 1, 2` by the explicit identity behind it). Where `A + B ≥ π/2` the derivative `Φ` vanishes,
so `Φ` is monotone on the whole segment (`PSDPowered.monotoneOn_of_zeroSet`, the paper's
one-dimensional gluing observation), and `L_r` is convex along every segment.

Main statement: `PSDPowered.convex_powTri` (**Lemma 4.2** for `1 < r ≤ 2`).
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

/-! ## Definitions -/

/-- The angle of a powered coordinate, `θ_r(x) = arccos (x^(1/r))`. -/
def triAng (r x : ℝ) : ℝ := arccos (x ^ (1 / r))

/-- The clipped cosine power `F_r(s) = (max (cos s) 0)^r`. -/
def clipPow (r s : ℝ) : ℝ := (max (cos s) 0) ^ r

/-- **The lower boundary (4.3)**, `L_r(x, y) = F_r(θ_r x + θ_r y)`. -/
def triLow (r x y : ℝ) : ℝ := clipPow r (triAng r x + triAng r y)

/-- `h_r(s) = (max (cos s) 0)^(r-1) sin s`, so that `F_r' = -r h_r`. -/
def triH (r s : ℝ) : ℝ := (max (cos s) 0) ^ (r - 1) * sin s

/-- `k_r(s) = cot s - (r - 1) tan s = h_r'(s) / h_r(s)` on `(0, π/2)`. -/
def triK (r s : ℝ) : ℝ := cos s / sin s - (r - 1) * (sin s / cos s)

/-- The derivative of `θ_r ∘ (x₀ + t d)`, as a function of the angle: `-(d / r) / h_r(θ)`. -/
def triU (r d θ : ℝ) : ℝ := -(d / r) * (triH r θ)⁻¹

/-- `Q_r(K₃)`: absolute `r`-th powers of the off-diagonal entries of the real three-by-three
correlation matrices. -/
def powTri (r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | ∃ a b c : ℝ, CorrPSD a b c ∧ x = (|a| ^ r, |b| ^ r, |c| ^ r)}

/-! ## Elementary facts -/

theorem continuous_triAng {r : ℝ} (hr : 0 < r) : Continuous (triAng r) :=
  continuous_arccos.comp (continuous_rpow_const (by positivity))

theorem continuous_clipPow {r : ℝ} (hr : 0 ≤ r) : Continuous (clipPow r) :=
  (continuous_rpow_const hr).comp (continuous_cos.max continuous_const)

theorem continuous_triH {r : ℝ} (hr : 1 ≤ r) : Continuous (triH r) :=
  ((continuous_rpow_const (by linarith)).comp (continuous_cos.max continuous_const)).mul
    continuous_sin

theorem triAng_nonneg (r x : ℝ) : 0 ≤ triAng r x := arccos_nonneg _

theorem triAng_le {r x : ℝ} (hx : 0 ≤ x) : triAng r x ≤ π / 2 :=
  arccos_le_pi_div_two.2 (rpow_nonneg hx _)

theorem triAng_pos {r x : ℝ} (hr : 0 < r) (hx0 : 0 ≤ x) (hx1 : x < 1) : 0 < triAng r x :=
  arccos_pos.2 (rpow_lt_one hx0 hx1 (by positivity))

theorem triAng_lt {r x : ℝ} (hx0 : 0 < x) : triAng r x < π / 2 :=
  arccos_lt_pi_div_two.2 (rpow_pos_of_pos hx0 _)

theorem cos_triAng {r x : ℝ} (hr : 0 < r) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    cos (triAng r x) = x ^ (1 / r) :=
  cos_arccos (by linarith [rpow_nonneg hx0 (1 / r)]) (rpow_le_one hx0 hx1 (by positivity))

theorem rpow_one_div_rpow {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) : (x ^ (1 / r)) ^ r = x := by
  rw [← rpow_mul hx, one_div_mul_cancel hr.ne', rpow_one]

theorem triAng_rpow {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) : triAng r (a ^ r) = arccos a := by
  unfold triAng
  rw [← rpow_mul ha, mul_one_div_cancel hr.ne', rpow_one]

theorem clipPow_nonneg (r s : ℝ) : 0 ≤ clipPow r s := rpow_nonneg (le_max_right _ _) _

theorem triLow_nonneg (r x y : ℝ) : 0 ≤ triLow r x y := clipPow_nonneg _ _

theorem triLow_comm (r x y : ℝ) : triLow r x y = triLow r y x := by
  unfold triLow; rw [add_comm]

theorem clipPow_eq_zero {r s : ℝ} (hr : 0 < r) (hs0 : π / 2 ≤ s) (hs1 : s ≤ π) :
    clipPow r s = 0 := by
  unfold clipPow
  rw [max_eq_right (cos_nonpos_of_pi_div_two_le_of_le hs0 (by linarith [pi_pos])),
    zero_rpow hr.ne']

theorem triH_eq_zero {r s : ℝ} (hr : 1 < r) (hs0 : π / 2 ≤ s) (hs1 : s ≤ π) :
    triH r s = 0 := by
  unfold triH
  rw [max_eq_right (cos_nonpos_of_pi_div_two_le_of_le hs0 (by linarith [pi_pos])),
    zero_rpow (by linarith), zero_mul]

theorem triH_pos {r s : ℝ} (hs0 : 0 < s) (hs1 : s < π / 2) : 0 < triH r s := by
  have hc : 0 < cos s := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hs1⟩
  have hsn : 0 < sin s := sin_pos_of_pos_of_lt_pi hs0 (by linarith [pi_pos])
  unfold triH
  rw [max_eq_left hc.le]
  exact mul_pos (rpow_pos_of_pos hc _) hsn

theorem triLow_zero_left {r y : ℝ} (hr : 0 < r) (hy : 0 ≤ y) : triLow r 0 y = 0 := by
  unfold triLow
  have h0 : triAng r 0 = π / 2 := by
    unfold triAng; rw [zero_rpow (by positivity), arccos_zero]
  rw [h0]
  exact clipPow_eq_zero hr (by linarith [triAng_nonneg r y]) (by linarith [triAng_le (r := r) hy])

theorem triLow_one_left {r y : ℝ} (hr : 0 < r) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    triLow r 1 y = y := by
  unfold triLow clipPow
  have h1 : triAng r 1 = 0 := by unfold triAng; rw [one_rpow, arccos_one]
  rw [h1, zero_add, cos_triAng hr hy0 hy1, max_eq_left (rpow_nonneg hy0 _),
    rpow_one_div_rpow hr hy0]

/-! ## Derivatives -/

/-- `w ↦ (max w 0)^r` is differentiable for `r > 1`. -/
theorem hasDerivAt_maxPow {r : ℝ} (hr : 1 < r) (w : ℝ) :
    HasDerivAt (fun w : ℝ => (max w 0) ^ r) (r * (max w 0) ^ (r - 1)) w := by
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · have h0 : (fun w : ℝ => (max w 0) ^ r) =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hw] with y hy
      rw [max_eq_right hy.le, zero_rpow (by linarith)]
    rw [max_eq_right hw.le, zero_rpow (by linarith), mul_zero]
    exact (hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq h0
  · rw [max_self, zero_rpow (by linarith), mul_zero]
    have h1 : HasDerivWithinAt (fun w : ℝ => (max w 0) ^ r) 0 (Ici 0) 0 := by
      have := (hasDerivAt_rpow_const (x := (0 : ℝ)) (p := r) (Or.inr hr.le)).hasDerivWithinAt
        (s := Ici 0)
      rw [zero_rpow (by linarith), mul_zero] at this
      refine this.congr (fun y hy => ?_) (by simp)
      rw [max_eq_left (mem_Ici.1 hy)]
    have h2 : HasDerivWithinAt (fun w : ℝ => (max w 0) ^ r) 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr (fun y hy => ?_) ?_
      · rw [max_eq_right (mem_Iic.1 hy), zero_rpow (by linarith)]
      · rw [max_self, zero_rpow (by linarith)]
    have := h2.union h1
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have h0 : (fun w : ℝ => (max w 0) ^ r) =ᶠ[𝓝 w] fun w => w ^ r := by
      filter_upwards [lt_mem_nhds hw] with y hy
      rw [max_eq_left hy.le]
    rw [max_eq_left hw.le]
    exact (hasDerivAt_rpow_const (Or.inl hw.ne')).congr_of_eventuallyEq h0

theorem hasDerivAt_clipPow {r : ℝ} (hr : 1 < r) (s : ℝ) :
    HasDerivAt (clipPow r) (-(r * triH r s)) s := by
  have := (hasDerivAt_maxPow hr (cos s)).comp s (hasDerivAt_cos s)
  unfold triH
  convert this using 1
  · rfl
  · ring

/-- `θ_r' = -(1/r) / h_r(θ_r)` on `(0, 1)`. -/
theorem hasDerivAt_triAng {r x : ℝ} (hr : 0 < r) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (triAng r) (triU r 1 (triAng r x)) x := by
  set w := x ^ (1 / r) with hw
  have hw0 : 0 < w := rpow_pos_of_pos hx0 _
  have hw1 : w < 1 := rpow_lt_one hx0.le hx1 (by positivity)
  have h1 := (hasDerivAt_arccos (by linarith) hw1.ne).comp x
    (hasDerivAt_rpow_const (p := 1 / r) (Or.inl hx0.ne'))
  refine h1.congr_deriv ?_
  have hH : triH r (triAng r x) = w ^ (r - 1) * √(1 - w ^ 2) := by
    unfold triH triAng
    rw [cos_arccos (by linarith) hw1.le, max_eq_left hw0.le, sin_arccos]
  have hsq : 0 < √(1 - w ^ 2) := sqrt_pos.2 (by nlinarith)
  have hwr : w ^ (r - 1) = x ^ (1 - 1 / r) := by
    rw [hw, ← rpow_mul hx0.le]; congr 1; field_simp
  have hxr : x ^ (1 / r - 1) = (x ^ (1 - 1 / r))⁻¹ := by
    rw [← rpow_neg hx0.le]; congr 1; ring
  have hpos : 0 < x ^ (1 - 1 / r) := rpow_pos_of_pos hx0 _
  unfold triU
  rw [hH, hwr, hxr]
  field_simp

theorem hasDerivAt_triH {r s : ℝ} (hs0 : 0 < s) (hs1 : s < π / 2) :
    HasDerivAt (triH r) (triH r s * triK r s) s := by
  have hc : 0 < cos s := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hs1⟩
  have hsn : 0 < sin s := sin_pos_of_pos_of_lt_pi hs0 (by linarith [pi_pos])
  have heq : triH r =ᶠ[𝓝 s] fun y => cos y ^ (r - 1) * sin y := by
    filter_upwards [(continuous_cos.tendsto s).eventually (lt_mem_nhds hc)] with y hy
    simp only [triH, max_eq_left hy.le]
  have hd := ((hasDerivAt_cos s).rpow_const (p := r - 1) (Or.inl hc.ne')).mul (hasDerivAt_sin s)
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [triH, max_eq_left hc.le, triK, rpow_sub_one hc.ne' (r - 1)]
  field_simp
  ring

/-! ## The bracket of (4.4) -/

/-- `cot X u² + cot Y v² - cot (X + Y) (u + v)² ≥ 0` when `sin X, sin Y, sin (X + Y) > 0`. -/
theorem cot_form {X Y u v : ℝ} (hX : 0 < sin X) (hY : 0 < sin Y) (hXY : 0 < sin (X + Y)) :
    0 ≤ cos X / sin X * u ^ 2 + cos Y / sin Y * v ^ 2 - cos (X + Y) / sin (X + Y) * (u + v) ^ 2 := by
  have hN : cos X * sin Y * sin (X + Y) * u ^ 2 + cos Y * sin X * sin (X + Y) * v ^ 2 -
      cos (X + Y) * sin X * sin Y * (u + v) ^ 2 =
      (sin Y * u - cos (X + Y) * sin X * v) ^ 2 + (1 - cos (X + Y) ^ 2) * sin X ^ 2 * v ^ 2 := by
    rw [sin_add, cos_add]
    linear_combination (cos Y ^ 2 * v ^ 2 + sin Y ^ 2 * u ^ 2 + sin Y ^ 2 * v ^ 2 - v ^ 2) *
      sin_sq_add_cos_sq X + (-cos X ^ 2 * v ^ 2 + v ^ 2) * sin_sq_add_cos_sq Y
  have hc : 0 ≤ 1 - cos (X + Y) ^ 2 := by nlinarith [sin_sq_add_cos_sq (X + Y)]
  have hNn : 0 ≤ cos X * sin Y * sin (X + Y) * u ^ 2 + cos Y * sin X * sin (X + Y) * v ^ 2 -
      cos (X + Y) * sin X * sin Y * (u + v) ^ 2 := by
    rw [hN]; positivity
  have hD : 0 < sin X * sin Y * sin (X + Y) := by positivity
  have hmul : (cos X / sin X * u ^ 2 + cos Y / sin Y * v ^ 2 -
      cos (X + Y) / sin (X + Y) * (u + v) ^ 2) * (sin X * sin Y * sin (X + Y)) =
      cos X * sin Y * sin (X + Y) * u ^ 2 + cos Y * sin X * sin (X + Y) * v ^ 2 -
      cos (X + Y) * sin X * sin Y * (u + v) ^ 2 := by
    field_simp
  exact (mul_nonneg_iff_of_pos_right hD).1 (by rw [hmul]; exact hNn)

theorem triK_split {r s : ℝ} (hs0 : 0 < s) (hs1 : s < π / 2) :
    triK r s = (2 - r) * (cos s / sin s) + 2 * (r - 1) * (cos (2 * s) / sin (2 * s)) := by
  have hc : 0 < cos s := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hs1⟩
  have hsn : 0 < sin s := sin_pos_of_pos_of_lt_pi hs0 (by linarith [pi_pos])
  have h2 : cos (2 * s) = cos s ^ 2 - sin s ^ 2 := by
    rw [cos_two_mul]; linarith [sin_sq_add_cos_sq s]
  rw [triK, h2, sin_two_mul]
  field_simp
  ring

/-- **The bracket of (4.4) is nonnegative** for `1 ≤ r ≤ 2`. -/
theorem triK_bracket {r A B u v : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hA : 0 < A) (hB : 0 < B)
    (hAB : A + B < π / 2) :
    0 ≤ triK r A * u ^ 2 + triK r B * v ^ 2 - triK r (A + B) * (u + v) ^ 2 := by
  have hsin : ∀ s, 0 < s → s < π → 0 < sin s := fun s h0 h1 => sin_pos_of_pos_of_lt_pi h0 h1
  have Q1 := cot_form (u := u) (v := v) (hsin A hA (by linarith [pi_pos]))
    (hsin B hB (by linarith [pi_pos])) (hsin (A + B) (by linarith) (by linarith [pi_pos]))
  have Q2 := cot_form (u := u) (v := v) (hsin (2 * A) (by linarith) (by linarith [pi_pos]))
    (hsin (2 * B) (by linarith) (by linarith [pi_pos]))
    (hsin (2 * A + 2 * B) (by linarith) (by linarith [pi_pos]))
  rw [show 2 * A + 2 * B = 2 * (A + B) by ring] at Q2
  rw [triK_split hA (by linarith), triK_split hB (by linarith),
    triK_split (by linarith) hAB]
  have e : ((2 - r) * (cos A / sin A) + 2 * (r - 1) * (cos (2 * A) / sin (2 * A))) * u ^ 2 +
      ((2 - r) * (cos B / sin B) + 2 * (r - 1) * (cos (2 * B) / sin (2 * B))) * v ^ 2 -
      ((2 - r) * (cos (A + B) / sin (A + B)) +
        2 * (r - 1) * (cos (2 * (A + B)) / sin (2 * (A + B)))) * (u + v) ^ 2 =
      (2 - r) * (cos A / sin A * u ^ 2 + cos B / sin B * v ^ 2 -
        cos (A + B) / sin (A + B) * (u + v) ^ 2) +
      2 * (r - 1) * (cos (2 * A) / sin (2 * A) * u ^ 2 + cos (2 * B) / sin (2 * B) * v ^ 2 -
        cos (2 * (A + B)) / sin (2 * (A + B)) * (u + v) ^ 2) := by ring
  rw [e]
  have h1 : 0 ≤ 2 - r := by linarith
  have h2 : 0 ≤ 2 * (r - 1) := by linarith
  exact add_nonneg (mul_nonneg h1 Q1) (mul_nonneg h2 Q2)

/-! ## One-dimensional gluing -/

/-- A continuous function on `(0, 1)` that vanishes where `S ≥ c` and has nonnegative derivative
where `S < c` is monotone (the paper's one-dimensional observation, in derivative form). -/
theorem monotoneOn_of_zeroSet {Φ S : ℝ → ℝ} {c : ℝ}
    (hΦ : ContinuousOn Φ (Ioo 0 1)) (hS : ContinuousOn S (Ioo 0 1))
    (hzero : ∀ t ∈ Ioo (0 : ℝ) 1, c ≤ S t → Φ t = 0)
    (hder : ∀ t ∈ Ioo (0 : ℝ) 1, S t < c → ∃ d, 0 ≤ d ∧ HasDerivAt Φ d t) :
    MonotoneOn Φ (Ioo 0 1) := by
  have step : ∀ a b, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → a ≤ b →
      (∀ t ∈ Ioo a b, S t < c) → Φ a ≤ Φ b := by
    intro a b ha hb hab hI
    have hsub : Icc a b ⊆ Ioo 0 1 := fun t ht =>
      ⟨lt_of_lt_of_le ha.1 ht.1, lt_of_le_of_lt ht.2 hb.2⟩
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) (hΦ.mono hsub) ?_ ?_
    · exact hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d, -, hd⟩ := hder t (hsub (Ioo_subset_Icc_self ht)) (hI t ht)
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d, hd0, hd⟩ := hder t (hsub (Ioo_subset_Icc_self ht)) (hI t ht)
      rw [hd.deriv]; exact hd0
  intro t1 ht1 t2 ht2 h12
  have hsub : Icc t1 t2 ⊆ Ioo 0 1 := fun t ht =>
    ⟨lt_of_lt_of_le ht1.1 ht.1, lt_of_le_of_lt ht.2 ht2.2⟩
  set K : Set ℝ := Icc t1 t2 ∩ S ⁻¹' Ici c with hKdef
  by_cases hK : K.Nonempty
  · have hcl : IsClosed K := (hS.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hKc : IsCompact K := isCompact_Icc.of_isClosed_subset hcl inter_subset_left
    have ha := hKc.sInf_mem hK
    have hb := hKc.sSup_mem hK
    have hΦa : Φ (sInf K) = 0 := hzero _ (hsub ha.1) ha.2
    have hΦb : Φ (sSup K) = 0 := hzero _ (hsub hb.1) hb.2
    have h1 : Φ t1 ≤ Φ (sInf K) := by
      refine step t1 (sInf K) ht1 (hsub ha.1) ha.1.1 fun t ht => ?_
      by_contra hc
      push Not at hc
      have htK : t ∈ K := ⟨⟨ht.1.le, ht.2.le.trans ha.1.2⟩, hc⟩
      exact absurd (csInf_le hKc.bddBelow htK) (not_le.2 ht.2)
    have h2 : Φ (sSup K) ≤ Φ t2 := by
      refine step (sSup K) t2 (hsub hb.1) ht2 hb.1.2 fun t ht => ?_
      by_contra hc
      push Not at hc
      have htK : t ∈ K := ⟨⟨hb.1.1.trans ht.1.le, ht.2.le⟩, hc⟩
      exact absurd (le_csSup hKc.bddAbove htK) (not_le.2 ht.1)
    linarith
  · refine step t1 t2 ht1 ht2 h12 fun t ht => ?_
    by_contra hc
    push Not at hc
    exact hK ⟨t, ⟨ht.1.le, ht.2.le⟩, hc⟩

/-! ## Convexity of `L_r` along segments -/

/-- **`L_r` is convex along every segment whose interior lies in the open square.** -/
theorem triLow_convex_seg {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) {x0 y0 dx dy : ℝ}
    (hx : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < x0 + t * dx ∧ x0 + t * dx < 1)
    (hy : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < y0 + t * dy ∧ y0 + t * dy < 1) :
    ConvexOn ℝ (Icc 0 1) (fun t => triLow r (x0 + t * dx) (y0 + t * dy)) := by
  have hr0 : 0 < r := by linarith
  set A : ℝ → ℝ := fun t => triAng r (x0 + t * dx) with hAdef
  set B : ℝ → ℝ := fun t => triAng r (y0 + t * dy) with hBdef
  set Φ : ℝ → ℝ := fun t => -(r * triH r (A t + B t)) * (triU r dx (A t) + triU r dy (B t))
    with hΦdef
  have hAr : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < A t ∧ A t < π / 2 := fun t ht =>
    ⟨triAng_pos hr0 (hx t ht).1.le (hx t ht).2, triAng_lt (hx t ht).1⟩
  have hBr : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < B t ∧ B t < π / 2 := fun t ht =>
    ⟨triAng_pos hr0 (hy t ht).1.le (hy t ht).2, triAng_lt (hy t ht).1⟩
  have hseg : ∀ (z0 d t : ℝ), HasDerivAt (fun t => z0 + t * d) d t := fun z0 d t => by
    simpa using ((hasDerivAt_id t).mul_const d).const_add z0
  have hA : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt A (triU r dx (A t)) t := by
    intro t ht
    have := (hasDerivAt_triAng hr0 (hx t ht).1 (hx t ht).2).comp t (hseg x0 dx t)
    refine this.congr_deriv ?_
    simp only [triU, A]
    ring
  have hB : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt B (triU r dy (B t)) t := by
    intro t ht
    have := (hasDerivAt_triAng hr0 (hy t ht).1 (hy t ht).2).comp t (hseg y0 dy t)
    refine this.congr_deriv ?_
    simp only [triU, B]
    ring
  have hφ : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => triLow r (x0 + t * dx) (y0 + t * dy)) (Φ t) t := by
    intro t ht
    exact (hasDerivAt_clipPow hr1 (A t + B t)).comp t ((hA t ht).add (hB t ht))
  have hAc : Continuous A := (continuous_triAng hr0).comp (by fun_prop)
  have hBc : Continuous B := (continuous_triAng hr0).comp (by fun_prop)
  have hHc := continuous_triH hr1.le
  have hΦc : ContinuousOn Φ (Ioo 0 1) := by
    have hinvA : ContinuousOn (fun t => (triH r (A t))⁻¹) (Ioo 0 1) :=
      (hHc.comp hAc).continuousOn.inv₀ fun t ht => (triH_pos (hAr t ht).1 (hAr t ht).2).ne'
    have hinvB : ContinuousOn (fun t => (triH r (B t))⁻¹) (Ioo 0 1) :=
      (hHc.comp hBc).continuousOn.inv₀ fun t ht => (triH_pos (hBr t ht).1 (hBr t ht).2).ne'
    have h1 : ContinuousOn (fun t => -(r * triH r (A t + B t))) (Ioo 0 1) :=
      ((continuous_const.mul (hHc.comp (hAc.add hBc))).neg).continuousOn
    exact h1.mul ((continuousOn_const.mul hinvA).add (continuousOn_const.mul hinvB))
  have hzero : ∀ t ∈ Ioo (0 : ℝ) 1, π / 2 ≤ A t + B t → Φ t = 0 := by
    intro t ht h
    simp only [Φ]
    rw [triH_eq_zero hr1 h (by linarith [(hAr t ht).2, (hBr t ht).2]), mul_zero, neg_zero,
      zero_mul]
  have hder : ∀ t ∈ Ioo (0 : ℝ) 1, A t + B t < π / 2 → ∃ d, 0 ≤ d ∧ HasDerivAt Φ d t := by
    intro t ht hS
    obtain ⟨hA0, hA1⟩ := hAr t ht
    obtain ⟨hB0, hB1⟩ := hBr t ht
    have hS0 : 0 < A t + B t := by linarith
    have hHA := triH_pos (r := r) hA0 hA1
    have hHB := triH_pos (r := r) hB0 hB1
    have hHS := triH_pos (r := r) hS0 hS
    have d1 := ((hasDerivAt_triH (r := r) hS0 hS).comp t ((hA t ht).add (hB t ht))).const_mul r
    have d2 := (((hasDerivAt_triH (r := r) hA0 hA1).comp t (hA t ht)).inv hHA.ne').const_mul
      (-(dx / r))
    have d3 := (((hasDerivAt_triH (r := r) hB0 hB1).comp t (hB t ht)).inv hHB.ne').const_mul
      (-(dy / r))
    have dΦ := d1.neg.mul (d2.add d3)
    refine ⟨_, ?_, dΦ⟩
    have key : -(r * (triH r (A t + B t) * triK r (A t + B t) *
        (triU r dx (A t) + triU r dy (B t)))) *
        (-(dx / r) * (triH r (A t))⁻¹ + -(dy / r) * (triH r (B t))⁻¹) +
        -(r * triH r (A t + B t)) *
        (-(dx / r) * (-(triH r (A t) * triK r (A t) * triU r dx (A t)) / triH r (A t) ^ 2) +
          -(dy / r) * (-(triH r (B t) * triK r (B t) * triU r dy (B t)) / triH r (B t) ^ 2)) =
        r * triH r (A t + B t) * (triK r (A t) * triU r dx (A t) ^ 2 +
          triK r (B t) * triU r dy (B t) ^ 2 -
          triK r (A t + B t) * (triU r dx (A t) + triU r dy (B t)) ^ 2) := by
      simp only [triU]
      field_simp
      ring
    exact (mul_nonneg (mul_nonneg hr0.le hHS.le)
      (triK_bracket hr1.le hr2 hA0 hB0 hS)).trans_eq key.symm
  have hmono := monotoneOn_of_zeroSet hΦc (hAc.add hBc).continuousOn hzero hder
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) ?_ ?_ ?_
  · exact ((continuous_clipPow hr0.le).comp (hAc.add hBc)).continuousOn
  · rw [interior_Icc]
    intro t ht
    exact (hφ t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs t ht hst
    rw [(hφ s hs).deriv, (hφ t ht).deriv]
    exact hmono hs ht hst

theorem segment_mem_Ioo {x0 x1 : ℝ} (h0 : x0 ∈ Icc (0 : ℝ) 1) (h1 : x1 ∈ Icc (0 : ℝ) 1)
    (hn0 : ¬ (x0 = 0 ∧ x1 = 0)) (hn1 : ¬ (x0 = 1 ∧ x1 = 1)) :
    ∀ t ∈ Ioo (0 : ℝ) 1, 0 < x0 + t * (x1 - x0) ∧ x0 + t * (x1 - x0) < 1 := by
  intro t ht
  obtain ⟨ht0, ht1⟩ := ht
  constructor
  · by_cases hx : x0 = 0
    · have : x1 ≠ 0 := fun h => hn0 ⟨hx, h⟩
      have : 0 < x1 := lt_of_le_of_ne h1.1 (Ne.symm this)
      subst hx; nlinarith
    · have : 0 < x0 := lt_of_le_of_ne h0.1 (Ne.symm hx)
      nlinarith [h1.1]
  · by_cases hx : x0 = 1
    · have : x1 ≠ 1 := fun h => hn1 ⟨hx, h⟩
      have : x1 < 1 := lt_of_le_of_ne h1.2 this
      subst hx; nlinarith
    · have : x0 < 1 := lt_of_le_of_ne h0.2 hx
      nlinarith [h1.2]

/-- **Convexity of the lower boundary `L_r` on `[0, 1]²`** for `1 < r ≤ 2`. -/
theorem triLow_convex {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) {x0 y0 x1 y1 a b : ℝ}
    (hx0 : x0 ∈ Icc (0 : ℝ) 1) (hy0 : y0 ∈ Icc (0 : ℝ) 1) (hx1 : x1 ∈ Icc (0 : ℝ) 1)
    (hy1 : y1 ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    triLow r (a * x0 + b * x1) (a * y0 + b * y1) ≤ a * triLow r x0 y0 + b * triLow r x1 y1 := by
  have hr0 : 0 < r := by linarith
  have hy : 0 ≤ a * y0 + b * y1 := by nlinarith [hy0.1, hy1.1]
  have hx : 0 ≤ a * x0 + b * x1 := by nlinarith [hx0.1, hx1.1]
  have hRHS : 0 ≤ a * triLow r x0 y0 + b * triLow r x1 y1 :=
    add_nonneg (mul_nonneg ha (triLow_nonneg _ _ _)) (mul_nonneg hb (triLow_nonneg _ _ _))
  by_cases h00 : x0 = 0 ∧ x1 = 0
  · obtain ⟨rfl, rfl⟩ := h00
    rw [show a * 0 + b * 0 = (0 : ℝ) by ring, triLow_zero_left hr0 hy]
    exact hRHS
  by_cases h11 : x0 = 1 ∧ x1 = 1
  · obtain ⟨rfl, rfl⟩ := h11
    rw [show a * 1 + b * 1 = (1 : ℝ) by linarith, triLow_one_left hr0 hy (by nlinarith [hy0.2, hy1.2]),
      triLow_one_left hr0 hy0.1 hy0.2, triLow_one_left hr0 hy1.1 hy1.2]
  by_cases g00 : y0 = 0 ∧ y1 = 0
  · obtain ⟨rfl, rfl⟩ := g00
    rw [show a * 0 + b * 0 = (0 : ℝ) by ring, triLow_comm, triLow_zero_left hr0 hx]
    exact hRHS
  by_cases g11 : y0 = 1 ∧ y1 = 1
  · obtain ⟨rfl, rfl⟩ := g11
    rw [show a * 1 + b * 1 = (1 : ℝ) by linarith, triLow_comm, triLow_one_left hr0 hx
      (by nlinarith [hx0.2, hx1.2]), triLow_comm r x0, triLow_one_left hr0 hx0.1 hx0.2,
      triLow_comm r x1, triLow_one_left hr0 hx1.1 hx1.2]
  have hc := triLow_convex_seg hr1 hr2 (x0 := x0) (y0 := y0) (dx := x1 - x0) (dy := y1 - y0)
    (segment_mem_Ioo hx0 hx1 h00 h11) (segment_mem_Ioo hy0 hy1 g00 g11)
  have := hc.2 (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, zero_mul, add_zero] at this
  have e1 : a * x0 + b * x1 = x0 + b * (x1 - x0) := by linear_combination x0 * hab
  have e2 : a * y0 + b * y1 = y0 + b * (y1 - y0) := by linear_combination y0 * hab
  rw [e1, e2]
  simpa using this

/-! ## The powered triangle -/

/-- The determinant of a correlation matrix with entries `cos α, cos β, cos γ`. -/
theorem corrDet_cos (α β γ : ℝ) :
    corrDet (cos α) (cos β) (cos γ) = (cos γ - cos (α + β)) * (cos (α - β) - cos γ) := by
  rw [cos_add, cos_sub]
  unfold corrDet
  linear_combination (-(sin β ^ 2)) * sin_sq_add_cos_sq α + (cos α ^ 2 - 1) * sin_sq_add_cos_sq β

/-- **Nonnegative correlations: PSD iff the angles satisfy the triangle inequalities.** -/
theorem corrDet_cos_nonneg_iff {α β γ : ℝ} (hα : α ∈ Icc 0 (π / 2)) (hβ : β ∈ Icc 0 (π / 2))
    (hγ : γ ∈ Icc 0 (π / 2)) :
    0 ≤ corrDet (cos α) (cos β) (cos γ) ↔ γ ≤ α + β ∧ α ≤ β + γ ∧ β ≤ α + γ := by
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨hγ0, hγ1⟩ := hγ
  have hpi := pi_pos
  rw [corrDet_cos]
  have habs : |α - β| ≤ α + β := abs_le.2 ⟨by linarith, by linarith⟩
  have hle : cos (α + β) ≤ cos (α - β) := by
    rw [← cos_abs (α - β)]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) habs
  have e1 : cos (α + β) ≤ cos γ ↔ γ ≤ α + β :=
    strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith⟩ ⟨hγ0, by linarith⟩
  have habs1 : |α - β| ≤ π := (abs_le.2 ⟨by linarith, by linarith⟩)
  have e2 : cos γ ≤ cos (α - β) ↔ |α - β| ≤ γ := by
    rw [← cos_abs (α - β)]
    exact strictAntiOn_cos.le_iff_ge ⟨hγ0, by linarith⟩ ⟨abs_nonneg _, habs1⟩
  constructor
  · intro h
    have h1 : cos (α + β) ≤ cos γ := by
      by_contra hc
      push Not at hc
      have : cos γ < cos (α - β) := lt_of_lt_of_le hc hle
      nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 this)]
    have h2 : cos γ ≤ cos (α - β) := by
      by_contra hc
      push Not at hc
      have : cos (α + β) < cos γ := lt_of_le_of_lt hle hc
      nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 this)]
    have h2' := abs_sub_le_iff.1 (e2.1 h2)
    exact ⟨e1.1 h1, by linarith [h2'.1], by linarith [h2'.2]⟩
  · rintro ⟨h1, h2, h3⟩
    have := e1.2 h1
    have := e2.2 (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)
    exact mul_nonneg (by linarith) (by linarith)

/-- **Angle description of `Q_r(K₃)`.** -/
theorem mem_powTri_iff {r : ℝ} (hr : 0 < r) {x y z : ℝ} :
    (x, y, z) ∈ powTri r ↔ x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 ∧ z ∈ Icc (0 : ℝ) 1 ∧
      triAng r z ≤ triAng r x + triAng r y ∧ triAng r x ≤ triAng r y + triAng r z ∧
      triAng r y ≤ triAng r x + triAng r z := by
  have hpi := pi_pos
  constructor
  · rintro ⟨a, b, c, h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨ha, hb, hc, hdet⟩ := corrPSD_iff.1 h
    have ha1 : |a| ≤ 1 := (sq_le_one_iff_abs_le_one a).1 ha
    have hb1 : |b| ≤ 1 := (sq_le_one_iff_abs_le_one b).1 hb
    have hc1 : |c| ≤ 1 := (sq_le_one_iff_abs_le_one c).1 hc
    have hI : ∀ t : ℝ, |t| ≤ 1 → |t| ^ r ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨rpow_nonneg (abs_nonneg _) _, rpow_le_one (abs_nonneg _) ht hr.le⟩
    refine ⟨hI a ha1, hI b hb1, hI c hc1, ?_⟩
    rw [triAng_rpow hr (abs_nonneg a), triAng_rpow hr (abs_nonneg b),
      triAng_rpow hr (abs_nonneg c)]
    have hJ : ∀ t : ℝ, |t| ≤ 1 → arccos |t| ∈ Icc 0 (π / 2) := fun t ht =>
      ⟨arccos_nonneg _, arccos_le_pi_div_two.2 (abs_nonneg _)⟩
    have hcos : ∀ t : ℝ, |t| ≤ 1 → cos (arccos |t|) = |t| := fun t ht =>
      cos_arccos (by linarith [abs_nonneg t]) ht
    have hdet' : 0 ≤ corrDet (cos (arccos |a|)) (cos (arccos |b|)) (cos (arccos |c|)) := by
      rw [hcos a ha1, hcos b hb1, hcos c hc1]
      unfold corrDet at hdet ⊢
      rw [sq_abs, sq_abs, sq_abs]
      have : a * b * c ≤ |a| * |b| * |c| := by
        rw [← abs_mul, ← abs_mul]; exact le_abs_self _
      linarith
    exact (corrDet_cos_nonneg_iff (hJ a ha1) (hJ b hb1) (hJ c hc1)).1 hdet'
  · rintro ⟨hx, hy, hz, h1, h2, h3⟩
    refine ⟨x ^ (1 / r), y ^ (1 / r), z ^ (1 / r), ?_, ?_⟩
    · have hK : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → triAng r t ∈ Icc 0 (π / 2) := fun t ht =>
        ⟨triAng_nonneg _ _, triAng_le ht.1⟩
      have hdet := (corrDet_cos_nonneg_iff (hK x hx) (hK y hy) (hK z hz)).2 ⟨h1, h2, h3⟩
      rw [cos_triAng hr hx.1 hx.2, cos_triAng hr hy.1 hy.2, cos_triAng hr hz.1 hz.2] at hdet
      have hsq : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → (t ^ (1 / r)) ^ 2 ≤ 1 := fun t ht => by
        have h0 := rpow_nonneg ht.1 (1 / r)
        have h1 := rpow_le_one ht.1 ht.2 (by positivity : (0 : ℝ) ≤ 1 / r)
        nlinarith
      exact corrPSD_iff.2 ⟨hsq x hx, hsq y hy, hsq z hz, hdet⟩
    · rw [abs_of_nonneg (rpow_nonneg hx.1 _), abs_of_nonneg (rpow_nonneg hy.1 _),
        abs_of_nonneg (rpow_nonneg hz.1 _), rpow_one_div_rpow hr hx.1, rpow_one_div_rpow hr hy.1,
        rpow_one_div_rpow hr hz.1]

/-- The angle inequality `θ_r z ≤ θ_r x + θ_r y` is the epigraph constraint `z ≥ L_r(x, y)`. -/
theorem triAng_le_iff {r : ℝ} (hr : 0 < r) {x y z : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    triAng r z ≤ triAng r x + triAng r y ↔ triLow r x y ≤ z := by
  have hpi := pi_pos
  have hx0 := triAng_nonneg r x
  have hy0 := triAng_nonneg r y
  have hx1 := triAng_le (r := r) hx.1
  have hy1 := triAng_le (r := r) hy.1
  have hz0 := triAng_nonneg r z
  have hz1 := triAng_le (r := r) hz.1
  unfold triLow
  by_cases hs : π / 2 ≤ triAng r x + triAng r y
  · rw [clipPow_eq_zero hr hs (by linarith)]
    exact ⟨fun _ => hz.1, fun _ => by linarith⟩
  · push Not at hs
    have hc : 0 < cos (triAng r x + triAng r y) := cos_pos_of_mem_Ioo ⟨by linarith, hs⟩
    unfold clipPow
    rw [max_eq_left hc.le]
    rw [← strictAntiOn_cos.le_iff_ge (a := triAng r x + triAng r y) (b := triAng r z)
      ⟨by linarith, by linarith⟩ ⟨hz0, by linarith⟩, cos_triAng hr hz.1 hz.2]
    conv_rhs => rw [← rpow_one_div_rpow hr hz.1]
    exact (rpow_le_rpow_iff hc.le (rpow_nonneg hz.1 _) hr).symm

/-- **Lemma 4.2.** `Q_r(K₃)` is convex for `1 < r ≤ 2`. -/
theorem convex_powTri {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) : Convex ℝ (powTri r) := by
  have hr0 : 0 < r := by linarith
  rintro ⟨x, y, z⟩ hP ⟨x', y', z'⟩ hQ a b ha hb hab
  rw [mem_powTri_iff hr0] at hP hQ
  obtain ⟨hx, hy, hz, h1, h2, h3⟩ := hP
  obtain ⟨hx', hy', hz', h1', h2', h3'⟩ := hQ
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have hI : ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → a * s + b * t ∈ Icc (0 : ℝ) 1 :=
    fun s t hs ht => (convex_Icc (0 : ℝ) 1) hs ht ha hb hab
  have hX := hI x x' hx hx'
  have hY := hI y y' hy hy'
  have hZ := hI z z' hz hz'
  rw [mem_powTri_iff hr0]
  refine ⟨hX, hY, hZ, ?_, ?_, ?_⟩
  · rw [triAng_le_iff hr0 hX hY hZ]
    rw [triAng_le_iff hr0 hx hy hz] at h1
    rw [triAng_le_iff hr0 hx' hy' hz'] at h1'
    calc triLow r (a * x + b * x') (a * y + b * y')
        ≤ a * triLow r x y + b * triLow r x' y' := triLow_convex hr1 hr2 hx hy hx' hy' ha hb hab
      _ ≤ a * z + b * z' := by nlinarith
  · rw [triAng_le_iff hr0 hY hZ hX]
    rw [triAng_le_iff hr0 hy hz hx] at h2
    rw [triAng_le_iff hr0 hy' hz' hx'] at h2'
    calc triLow r (a * y + b * y') (a * z + b * z')
        ≤ a * triLow r y z + b * triLow r y' z' := triLow_convex hr1 hr2 hy hz hy' hz' ha hb hab
      _ ≤ a * x + b * x' := by nlinarith
  · rw [triAng_le_iff hr0 hX hZ hY]
    rw [triAng_le_iff hr0 hx hz hy] at h3
    rw [triAng_le_iff hr0 hx' hz' hy'] at h3'
    calc triLow r (a * x + b * x') (a * z + b * z')
        ≤ a * triLow r x z + b * triLow r x' z' := triLow_convex hr1 hr2 hx hz hx' hz' ha hb hab
      _ ≤ a * y + b * y' := by nlinarith

end PSDPowered
