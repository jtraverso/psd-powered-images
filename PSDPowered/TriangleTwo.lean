/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.Basic

/-!
# The squared triangle (Paper III, Proposition 2.2)

Real three-by-three correlation matrices with off-diagonal entries `a = R₁₂`, `b = R₁₃`,
`c = R₂₃` are described by their quadratic form `corrQ a b c` (`PSDPowered.CorrPSD`).

* `PSDPowered.corrPSD_iff`: `R ⪰ 0 ↔ a², b², c² ≤ 1 ∧ 1 - a² - b² - c² + 2abc ≥ 0`.
* `PSDPowered.sqTri`: the squared image `Q₂(K₃) = {(a², b², c²) : R ⪰ 0}`.
* `PSDPowered.mem_sqTri_iff_lift`: **Proposition 2.2, homogeneous form (2.3).**
  `x ∈ Q₂(K₃)` iff there are `0 ≤ λ ≤ 1` and `W ⪰ 0` with `W_ii = λ` and
  `x_ij = (λ + W_ij)/2`. The lifted matrix is written through its quadratic form `liftQ`.
* `PSDPowered.mem_sqTri_iff`: the explicit description (2.4):
  `x ∈ [0,1]³` and `x₁ + x₂ + x₃ - 1 ≤ 2 √(x₁ x₂ x₃)`.
* `PSDPowered.convex_sqTri`: `Q₂(K₃)` is convex.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PSDPowered

/-- The quadratic form of the correlation matrix `[[1,a,b],[a,1,c],[b,c,1]]`. -/
def corrQ (a b c y₁ y₂ y₃ : ℝ) : ℝ :=
  y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + 2 * a * y₁ * y₂ + 2 * b * y₁ * y₃ + 2 * c * y₂ * y₃

/-- The correlation matrix `[[1,a,b],[a,1,c],[b,c,1]]` is positive semidefinite. -/
def CorrPSD (a b c : ℝ) : Prop := ∀ y₁ y₂ y₃, 0 ≤ corrQ a b c y₁ y₂ y₃

/-- Its determinant. -/
def corrDet (a b c : ℝ) : ℝ := 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c

/-- **The three-by-three PSD criterion** for correlation matrices. -/
theorem corrPSD_iff {a b c : ℝ} :
    CorrPSD a b c ↔ a ^ 2 ≤ 1 ∧ b ^ 2 ≤ 1 ∧ c ^ 2 ≤ 1 ∧ 0 ≤ corrDet a b c := by
  constructor
  · intro h
    have ha : a ^ 2 ≤ 1 := by have := h 1 (-a) 0; unfold corrQ at this; nlinarith
    have hb : b ^ 2 ≤ 1 := by have := h 1 0 (-b); unfold corrQ at this; nlinarith
    have hc : c ^ 2 ≤ 1 := by have := h 0 1 (-c); unfold corrQ at this; nlinarith
    refine ⟨ha, hb, hc, ?_⟩
    -- adjugate columns
    have h3 := h (a * c - b) (a * b - c) (1 - a ^ 2)
    have h1 := h (1 - c ^ 2) (b * c - a) (a * c - b)
    have h2 := h (b * c - a) (1 - b ^ 2) (a * b - c)
    have e3 : corrQ a b c (a * c - b) (a * b - c) (1 - a ^ 2) = corrDet a b c * (1 - a ^ 2) := by
      unfold corrQ corrDet; ring
    have e1 : corrQ a b c (1 - c ^ 2) (b * c - a) (a * c - b) = corrDet a b c * (1 - c ^ 2) := by
      unfold corrQ corrDet; ring
    have e2 : corrQ a b c (b * c - a) (1 - b ^ 2) (a * b - c) = corrDet a b c * (1 - b ^ 2) := by
      unfold corrQ corrDet; ring
    rw [e3] at h3; rw [e1] at h1; rw [e2] at h2
    rcases lt_or_eq_of_le ha with ha' | ha'
    · exact (mul_nonneg_iff_of_pos_right (by linarith)).1 h3
    rcases lt_or_eq_of_le hb with hb' | hb'
    · exact (mul_nonneg_iff_of_pos_right (by linarith)).1 h2
    rcases lt_or_eq_of_le hc with hc' | hc'
    · exact (mul_nonneg_iff_of_pos_right (by linarith)).1 h1
    -- all entries are `±1`
    have h4 := h 1 (-a) (-b)
    unfold corrQ at h4
    have habc : (a * b * c) ^ 2 = 1 := by rw [mul_pow, mul_pow, ha', hb', hc']; norm_num
    have h5 : 1 / 2 ≤ a * b * c := by nlinarith
    have h6 : a * b * c = 1 := by nlinarith
    unfold corrDet
    nlinarith
  · rintro ⟨ha, hb, hc, hdet⟩ y₁ y₂ y₃
    unfold corrDet at hdet
    unfold corrQ
    rcases lt_or_eq_of_le ha with ha' | ha'
    · have hpos : 0 < 1 - a ^ 2 := by linarith
      have key : (1 - a ^ 2) * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + 2 * a * y₁ * y₂ + 2 * b * y₁ * y₃ +
          2 * c * y₂ * y₃) = (1 - a ^ 2) * (y₁ + a * y₂ + b * y₃) ^ 2 +
          ((1 - a ^ 2) * y₂ + (c - a * b) * y₃) ^ 2 +
          (1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c) * y₃ ^ 2 := by ring
      have : 0 ≤ (1 - a ^ 2) * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + 2 * a * y₁ * y₂ + 2 * b * y₁ * y₃ +
          2 * c * y₂ * y₃) := by
        rw [key]; positivity
      exact (mul_nonneg_iff_of_pos_left hpos).1 this
    · -- `a² = 1` forces `b = a c`
      have hb' : (b - a * c) ^ 2 = 0 := by
        have : (b - a * c) ^ 2 = -(1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c) := by
          have : (a * c) ^ 2 = c ^ 2 := by rw [mul_pow, ha', one_mul]
          nlinarith
        nlinarith [sq_nonneg (b - a * c)]
      have hbac : b = a * c := by nlinarith [sq_nonneg (b - a * c)]
      have key : y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + 2 * a * y₁ * y₂ + 2 * b * y₁ * y₃ + 2 * c * y₂ * y₃ =
          (y₁ + a * y₂ + b * y₃) ^ 2 + (1 - b ^ 2) * y₃ ^ 2 := by
        subst hbac
        have : a ^ 2 = 1 := ha'
        linear_combination (-(y₂ ^ 2) - 2 * c * y₂ * y₃ - c ^ 2 * y₃ ^ 2 + c ^ 2 * y₃ ^ 2) * this
      rw [key]
      have : 0 ≤ 1 - b ^ 2 := by linarith
      positivity

/-- Scaling the off-diagonal entries by `t ∈ [0, 1]` preserves positive semidefiniteness. -/
theorem corrPSD_scale {a b c t : ℝ} (h : CorrPSD a b c) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    CorrPSD (t * a) (t * b) (t * c) := by
  intro y₁ y₂ y₃
  have e : corrQ (t * a) (t * b) (t * c) y₁ y₂ y₃ =
      (1 - t) * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2) + t * corrQ a b c y₁ y₂ y₃ := by
    unfold corrQ; ring
  rw [e]
  have := h y₁ y₂ y₃
  have : 0 ≤ 1 - t := by linarith
  positivity

/-- `Q₂(K₃)`: squared off-diagonal entries of real three-by-three correlation matrices. -/
def sqTri : Set (ℝ × ℝ × ℝ) :=
  {x | ∃ a b c : ℝ, CorrPSD a b c ∧ x = (a ^ 2, b ^ 2, c ^ 2)}

/-- The quadratic form of the lifted matrix `W` with diagonal `λ` and `W_ij = 2 x_ij - λ`. -/
def liftQ (l p q s y₁ y₂ y₃ : ℝ) : ℝ :=
  l * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2) + 2 * (2 * p - l) * y₁ * y₂ + 2 * (2 * q - l) * y₁ * y₃ +
    2 * (2 * s - l) * y₂ * y₃

/-- The lifted system (2.3): `0 ≤ λ ≤ 1` and `W ⪰ 0`. -/
def LiftPSD (l p q s : ℝ) : Prop := 0 ≤ l ∧ l ≤ 1 ∧ ∀ y₁ y₂ y₃, 0 ≤ liftQ l p q s y₁ y₂ y₃

theorem liftQ_eq {l p q s : ℝ} (hl : 0 < l) (y₁ y₂ y₃ : ℝ) :
    liftQ l p q s y₁ y₂ y₃ =
      l * corrQ ((2 * p - l) / l) ((2 * q - l) / l) ((2 * s - l) / l) y₁ y₂ y₃ := by
  unfold liftQ corrQ
  field_simp

/-- Identity (2.5): the determinant of the shifted correlation matrix. -/
theorem corrDet_shift (p q s : ℝ) :
    corrDet (2 * p - 1) (2 * q - 1) (2 * s - 1) = 4 * (4 * p * q * s - (p + q + s - 1) ^ 2) := by
  unfold corrDet; ring

theorem liftPSD_iff_of_pos {l p q s : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    LiftPSD l p q s ↔ 0 ≤ p ∧ p ≤ l ∧ 0 ≤ q ∧ q ≤ l ∧ 0 ≤ s ∧ s ≤ l ∧
      (p / l + q / l + s / l - 1) ^ 2 ≤ 4 * (p / l) * (q / l) * (s / l) := by
  have hcorr : LiftPSD l p q s ↔ CorrPSD ((2 * p - l) / l) ((2 * q - l) / l) ((2 * s - l) / l) := by
    constructor
    · rintro ⟨-, -, h⟩ y₁ y₂ y₃
      have := h y₁ y₂ y₃
      rw [liftQ_eq hl] at this
      exact (mul_nonneg_iff_of_pos_left hl).1 this
    · intro h
      refine ⟨hl.le, hl1, fun y₁ y₂ y₃ => ?_⟩
      rw [liftQ_eq hl]
      exact mul_nonneg hl.le (h y₁ y₂ y₃)
  rw [hcorr, corrPSD_iff]
  have e : ∀ t, (2 * t - l) / l = 2 * (t / l) - 1 := fun t => by field_simp
  rw [e p, e q, e s, corrDet_shift]
  have hsq : ∀ t, (2 * (t / l) - 1) ^ 2 ≤ 1 ↔ 0 ≤ t ∧ t ≤ l := by
    intro t
    constructor
    · intro h
      have h1 : 0 ≤ t / l := by nlinarith
      have h2 : t / l ≤ 1 := by nlinarith
      refine ⟨?_, (div_le_one hl).1 h2⟩
      have := mul_nonneg h1 hl.le
      rwa [div_mul_cancel₀ t hl.ne'] at this
    · rintro ⟨h1, h2⟩
      have h1' : 0 ≤ t / l := div_nonneg h1 hl.le
      have h2' : t / l ≤ 1 := (div_le_one hl).2 h2
      nlinarith
  rw [hsq p, hsq q, hsq s]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩
    exact ⟨h1, h2, h3, h4, h5, h6, by nlinarith⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, by nlinarith⟩

/-- The explicit criterion (2.4) for nonnegative magnitudes. -/
theorem corrPSD_sqrt {p q s : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (h : p + q + s - 1 ≤ 2 * Real.sqrt (p * q * s)) :
    CorrPSD (Real.sqrt p) (Real.sqrt q) (Real.sqrt s) := by
  rw [corrPSD_iff]
  refine ⟨by rw [Real.sq_sqrt hp]; exact hp1, by rw [Real.sq_sqrt hq]; exact hq1,
    by rw [Real.sq_sqrt hs]; exact hs1, ?_⟩
  unfold corrDet
  rw [Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sq_sqrt hs]
  have : Real.sqrt p * Real.sqrt q * Real.sqrt s = Real.sqrt (p * q * s) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hp]
  have h2 : 2 * Real.sqrt p * Real.sqrt q * Real.sqrt s = 2 * Real.sqrt (p * q * s) := by
    rw [← this]; ring
  have h3 : 2 * (Real.sqrt p * Real.sqrt q * Real.sqrt s) = 2 * Real.sqrt (p * q * s) := by
    rw [this]
  first | linarith | nlinarith [h2, h3]

/-- **Proposition 2.2, explicit form (2.4).** -/
theorem mem_sqTri_iff {p q s : ℝ} :
    (p, q, s) ∈ sqTri ↔ 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧
      p + q + s - 1 ≤ 2 * Real.sqrt (p * q * s) := by
  constructor
  · rintro ⟨a, b, c, h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨ha, hb, hc, hdet⟩ := corrPSD_iff.1 h
    refine ⟨sq_nonneg a, ha, sq_nonneg b, hb, sq_nonneg c, hc, ?_⟩
    have : Real.sqrt (a ^ 2 * b ^ 2 * c ^ 2) = |a * b * c| := by
      rw [← Real.sqrt_sq_eq_abs]; congr 1; ring
    rw [this]
    unfold corrDet at hdet
    have := le_abs_self (a * b * c)
    linarith
  · rintro ⟨hp, hp1, hq, hq1, hs, hs1, h⟩
    exact ⟨_, _, _, corrPSD_sqrt hp hp1 hq hq1 hs hs1 h,
      by rw [Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sq_sqrt hs]⟩

/-- **Proposition 2.2, homogeneous form (2.3).** `x ∈ Q₂(K₃)` iff for some `0 ≤ λ ≤ 1` the
matrix `W` with diagonal `λ` and off-diagonal entries `2 x_ij - λ` is positive semidefinite. -/
theorem mem_sqTri_iff_lift {p q s : ℝ} : (p, q, s) ∈ sqTri ↔ ∃ l, LiftPSD l p q s := by
  rw [mem_sqTri_iff]
  constructor
  · rintro ⟨hp, hp1, hq, hq1, hs, hs1, h⟩
    by_cases hσ : 1 ≤ p + q + s
    · refine ⟨1, (liftPSD_iff_of_pos one_pos le_rfl).2 ⟨hp, hp1, hq, hq1, hs, hs1, ?_⟩⟩
      simp only [div_one]
      have h0 : 0 ≤ p + q + s - 1 := by linarith
      have h2 := Real.sq_sqrt (show 0 ≤ p * q * s by positivity)
      have h3 : (p + q + s - 1) ^ 2 ≤ (2 * Real.sqrt (p * q * s)) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
      nlinarith
    · push_neg at hσ
      by_cases h0 : p + q + s = 0
      · have hp0 : p = 0 := by linarith
        have hq0 : q = 0 := by linarith
        have hs0 : s = 0 := by linarith
        subst hp0 hq0 hs0
        refine ⟨0, le_rfl, zero_le_one, fun y₁ y₂ y₃ => ?_⟩
        unfold liftQ; simp
      · have hl : 0 < p + q + s := lt_of_le_of_ne (by positivity) (Ne.symm h0)
        refine ⟨p + q + s, (liftPSD_iff_of_pos hl hσ.le).2
          ⟨hp, by linarith, hq, by linarith, hs, by linarith, ?_⟩⟩
        have e : p / (p + q + s) + q / (p + q + s) + s / (p + q + s) - 1 = 0 := by
          field_simp; ring
        rw [e]
        have : 0 ≤ 4 * (p / (p + q + s)) * (q / (p + q + s)) * (s / (p + q + s)) := by
          positivity
        nlinarith
  · rintro ⟨l, hlift⟩
    obtain ⟨hl0, hl1, hq⟩ := hlift
    rcases lt_or_eq_of_le hl0 with hl | hl
    · obtain ⟨hp, hpl, hq', hql, hs, hsl, hdet⟩ :=
        (liftPSD_iff_of_pos hl hl1).1 ⟨hl0, hl1, hq⟩
      -- normalized magnitudes
      set p' := p / l
      set q' := q / l
      set s' := s / l
      have hp' : 0 ≤ p' := div_nonneg hp hl.le
      have hq'' : 0 ≤ q' := div_nonneg hq' hl.le
      have hs' : 0 ≤ s' := div_nonneg hs hl.le
      have hp1' : p' ≤ 1 := (div_le_one hl).2 hpl
      have hq1' : q' ≤ 1 := (div_le_one hl).2 hql
      have hs1' : s' ≤ 1 := (div_le_one hl).2 hsl
      have hcrit : p' + q' + s' - 1 ≤ 2 * Real.sqrt (p' * q' * s') := by
        have h1 : |p' + q' + s' - 1| ≤ Real.sqrt (4 * p' * q' * s') :=
          Real.abs_le_sqrt hdet
        have h2 : Real.sqrt (4 * p' * q' * s') = 2 * Real.sqrt (p' * q' * s') := by
          rw [show 4 * p' * q' * s' = 2 ^ 2 * (p' * q' * s') by ring,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        linarith [le_abs_self (p' + q' + s' - 1)]
      have hc := corrPSD_scale (corrPSD_sqrt hp' hp1' hq'' hq1' hs' hs1' hcrit)
        (Real.sqrt_nonneg l) (Real.sqrt_le_one.mpr hl1)
      have hfin : ((Real.sqrt l * Real.sqrt p') ^ 2, (Real.sqrt l * Real.sqrt q') ^ 2,
          (Real.sqrt l * Real.sqrt s') ^ 2) = (p, q, s) := by
        simp only [mul_pow, Real.sq_sqrt hl0, Real.sq_sqrt hp', Real.sq_sqrt hq'',
          Real.sq_sqrt hs', p', q', s']
        field_simp
      have hmem : (p, q, s) ∈ sqTri := ⟨_, _, _, hc, hfin.symm⟩
      exact mem_sqTri_iff.1 hmem
    · subst hl
      have hp : p = 0 := by
        have h1 := hq 1 1 0
        have h2 := hq 1 (-1) 0
        unfold liftQ at h1 h2
        linarith
      have hq0 : q = 0 := by
        have h1 := hq 1 0 1
        have h2 := hq 1 0 (-1)
        unfold liftQ at h1 h2
        linarith
      have hs : s = 0 := by
        have h1 := hq 0 1 1
        have h2 := hq 0 1 (-1)
        unfold liftQ at h1 h2
        linarith
      subst hp hq0 hs
      norm_num

/-- `Q₂(K₃)` is convex. -/
theorem convex_sqTri : Convex ℝ sqTri := by
  rintro ⟨p, q, s⟩ hx ⟨p', q', s'⟩ hy a b ha hb hab
  obtain ⟨l, hl0, hl1, hl⟩ := mem_sqTri_iff_lift.1 hx
  obtain ⟨l', hl0', hl1', hl'⟩ := mem_sqTri_iff_lift.1 hy
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine mem_sqTri_iff_lift.2 ⟨a * l + b * l', by positivity, ?_, fun y₁ y₂ y₃ => ?_⟩
  · nlinarith
  · have e : liftQ (a * l + b * l') (a * p + b * p') (a * q + b * q') (a * s + b * s') y₁ y₂ y₃ =
        a * liftQ l p q s y₁ y₂ y₃ + b * liftQ l' p' q' s' y₁ y₂ y₃ := by
      unfold liftQ; ring
    rw [e]
    have := hl y₁ y₂ y₃
    have := hl' y₁ y₂ y₃
    positivity

end PSDPowered
