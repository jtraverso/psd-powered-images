/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.Gadget73

/-!
# Appendix A (Paper III): the quantitative two-prism estimate

Three orthonormal triples `A = (a_j)`, `B = (b_i)`, `X = (x_i)` form two prisms when
`a_i ⊥ b_i` and `b_i ⊥ x_i`. Their *loss* is `L = a² + b²` with
`a² = ∑_i (1 - ∑_j ⟪a_j, b_i⟫²)` and `b² = ∑_i (1 - ∑_j ⟪a_j, x_i⟫²)` (the squared Frobenius
norms `‖(I - P_A) P_B‖²`, `‖(I - P_A) P_X‖²`).

* `PSDPowered.two_prism_const`: `a² + ((1 + √2) a + √2 b)² ≤ (8126/945)(a² + b²)`.
* `PSDPowered.one_prism`: the one-prism estimate (largest entries in distinct rows; every line
  of `F` is close to a line of `E`).
* `PSDPowered.frob_bound`: `‖(I - P_B) P_X‖² ≤ (a + b)²`.
* `PSDPowered.two_prism`: **Appendix A.** If `L ≤ 5/43`, every `x_i` has a unique palette
  index `j` with `⟪a_j, x_i⟫² > 1/2`.
* `PSDPowered.gadget_two_prism`: the same statement for a copy of the gadget of Theorem 7.3
  with copy loss at most `5/43` (`PSDPowered.copyLoss`).

The paper argues with angles between lines (`sin(π/4 - arcsin a)`); here the final step is the
equivalent algebraic inequality `cos θ₁ cos θ₂ - sin θ₁ sin θ₂ > 1/√2`
(`PSDPowered.overlap_half`), and the Frobenius triangle inequality is proved entrywise
(Minkowski over the three columns and a Schur-product step, `PSDPowered.schur_step`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

/-! ## The numerical constant -/

/-- **The constant `8126/945` of Appendix A.** For all real `a, b`,
`a² + ((1 + √2) a + √2 b)² ≤ (8126/945)(a² + b²)`. -/
theorem two_prism_const (a b : ℝ) :
    a ^ 2 + ((1 + √2) * a + √2 * b) ^ 2 ≤ 8126 / 945 * (a ^ 2 + b ^ 2) := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hlt : √2 < 99 / 70 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hab : 2 * a * b ≤ 14 / 27 * a ^ 2 + 27 / 14 * b ^ 2 := by
    nlinarith [sq_nonneg (14 / 27 * a - b)]
  have hexp : a ^ 2 + ((1 + √2) * a + √2 * b) ^ 2 =
      (4 + 2 * √2) * a ^ 2 + (2 + √2) * (2 * a * b) + 2 * b ^ 2 := by
    linear_combination (a + b) ^ 2 * h2
  rw [hexp]
  have hc : 0 ≤ 2 + √2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hab hc, mul_nonneg (sq_nonneg a) (sub_nonneg.2 hlt.le),
    mul_nonneg (sq_nonneg b) (sub_nonneg.2 hlt.le)]

/-- With loss at most `5/43` the constant gives `8126/8127 < 1`. -/
theorem two_prism_lt_one {a b : ℝ} (hL : a ^ 2 + b ^ 2 ≤ 5 / 43) :
    a ^ 2 + ((1 + √2) * a + √2 * b) ^ 2 < 1 := by
  have := two_prism_const a b
  nlinarith

/-! ## The one-prism estimate -/

/-- Two entries in a common row of two columns cannot both be large. -/
theorem prism_pair {p q rp rq : ℝ} (hp : 0 ≤ rp) (hq : 0 ≤ rq) (hs : rp + rq < 1 / 2)
    (hpq : (p * q) ^ 2 ≤ rp * rq) (hP : (1 - rp) / 2 ≤ p ^ 2) : q ^ 2 < (1 - rq) / 2 := by
  by_contra hQ
  push_neg at hQ
  have h1 : (1 - rp) / 2 * ((1 - rq) / 2) ≤ p ^ 2 * q ^ 2 :=
    mul_le_mul hP hQ (by linarith) (sq_nonneg _)
  rw [mul_pow] at hpq
  nlinarith [mul_nonneg hp hq, sq_nonneg (rp - rq),
    mul_le_mul_of_nonneg_left hs.le (add_nonneg hp hq)]

/-- **The scalar core of the one-prism estimate.** Column `j` has off-diagonal entries `m_kj`
(the larger) and `m_lj`; the columns have residuals `r_j, r_k, r_l` with sum `< 1/2`, and the
products of two columns are bounded by Cauchy–Schwarz on the residuals. Then
`m_kj² ≥ 1 - (r_j + r_k + r_l)`. -/
theorem prism_scalar {mkj mlj mjk mlk mjl mkl rj rk rl : ℝ}
    (hrj : 0 ≤ rj) (hrk : 0 ≤ rk) (hrl : 0 ≤ rl) (hC : rj + rk + rl < 1 / 2)
    (hj : mkj ^ 2 + mlj ^ 2 = 1 - rj) (hk : mjk ^ 2 + mlk ^ 2 = 1 - rk)
    (hl : mjl ^ 2 + mkl ^ 2 = 1 - rl)
    (hjk : (mlj * mlk) ^ 2 ≤ rj * rk) (hjl : (mkj * mkl) ^ 2 ≤ rj * rl)
    (hkl : (mjk * mjl) ^ 2 ≤ rk * rl) (hbig : mlj ^ 2 ≤ mkj ^ 2) :
    1 - (rj + rk + rl) ≤ mkj ^ 2 := by
  have hA : (1 - rj) / 2 ≤ mkj ^ 2 := by linarith
  have h1 : mkl ^ 2 < (1 - rl) / 2 := prism_pair hrj hrl (by linarith) hjl hA
  have h2 : (1 - rl) / 2 ≤ mjl ^ 2 := by linarith
  have h3 : mjk ^ 2 < (1 - rk) / 2 :=
    prism_pair hrl hrk (by linarith) (by rw [mul_comm mjl, mul_comm rl]; exact hkl) h2
  have h4 : (1 - rk) / 2 ≤ mlk ^ 2 := by linarith
  have h5 : mlj ^ 2 ≤ rk := by
    by_contra h
    push_neg at h
    have hpos : rj < mlk ^ 2 := by linarith
    have hlt : rk * rj < mlj ^ 2 * mlk ^ 2 :=
      calc rk * rj ≤ rk * mlk ^ 2 := mul_le_mul_of_nonneg_left hpos.le hrk
        _ < mlj ^ 2 * mlk ^ 2 := mul_lt_mul_of_pos_right h (by linarith)
    rw [mul_pow] at hjk
    linarith
  linarith

theorem sum_fin_three_eq {j k l : Fin 3} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (g : Fin 3 → ℝ) : ∑ i, g i = g j + g k + g l := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {j, k, l} := by
    revert j k l
    decide
  rw [huniv, Finset.sum_insert (by simp [hjk, hjl]), Finset.sum_insert (by simp [hkl]),
    Finset.sum_singleton]
  ring

/-- **One column of the one-prism estimate**, for a real `3 × 3` matrix with zero diagonal. -/
theorem prism_col (m : Fin 3 → Fin 3 → ℝ) (r : Fin 3 → ℝ) (hd : ∀ j, m j j = 0)
    (hcol : ∀ j, ∑ i, m i j ^ 2 = 1 - r j) (hr : ∀ j, 0 ≤ r j)
    (hprod : ∀ j k, j ≠ k → (∑ i, m i j * m i k) ^ 2 ≤ r j * r k) (hC : ∑ i, r i < 1 / 2)
    {j k l : Fin 3} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ i, 1 - ∑ i, r i ≤ m i j ^ 2 := by
  have hs := sum_fin_three_eq hjk hjl hkl
  have hs' := sum_fin_three_eq hjk.symm hkl hjl
  have hs'' := sum_fin_three_eq hjl.symm hkl.symm hjk
  have cj : m k j ^ 2 + m l j ^ 2 = 1 - r j := by
    have := hcol j; rw [hs, hd j] at this; linarith [this, show (0 : ℝ) ^ 2 = 0 by norm_num]
  have ck : m j k ^ 2 + m l k ^ 2 = 1 - r k := by
    have := hcol k; rw [hs', hd k] at this; linarith [this, show (0 : ℝ) ^ 2 = 0 by norm_num]
  have cl : m j l ^ 2 + m k l ^ 2 = 1 - r l := by
    have := hcol l; rw [hs'', hd l] at this; linarith [this, show (0 : ℝ) ^ 2 = 0 by norm_num]
  have pjk : (m l j * m l k) ^ 2 ≤ r j * r k := by
    have := hprod j k hjk; rw [hs, hd j, hd k] at this; simpa using this
  have pjl : (m k j * m k l) ^ 2 ≤ r j * r l := by
    have := hprod j l hjl; rw [hs, hd j, hd l] at this; simpa using this
  have pkl : (m j k * m j l) ^ 2 ≤ r k * r l := by
    have := hprod k l hkl; rw [hs, hd k, hd l] at this; simpa using this
  have hC' : r j + r k + r l < 1 / 2 := by rw [← hs r]; exact hC
  rw [hs r]
  rcases le_total (m l j ^ 2) (m k j ^ 2) with h | h
  · exact ⟨k, prism_scalar (hr j) (hr k) (hr l) hC' cj ck cl pjk pjl pkl h⟩
  · refine ⟨l, ?_⟩
    have := prism_scalar (mkj := m l j) (mlj := m k j) (mjk := m j l) (mlk := m k l)
      (mjl := m j k) (mkl := m l k) (rk := r l) (rl := r k) (hr j) (hr l) (hr k) (by linarith)
      (by linarith) cl ck pjl pjk (by rw [mul_comm (m j l), mul_comm (r l)]; exact pkl) h
    linarith

section Vectors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_self_of_orthonormal {k : ℕ} {e : Fin k → E} (he : Orthonormal ℝ e) (i : Fin k) :
    ⟪e i, e i⟫_ℝ = 1 := by
  have := (orthonormal_iff_ite.1 he) i i
  simpa using this

theorem inner_of_orthonormal {k : ℕ} {e : Fin k → E} (he : Orthonormal ℝ e) {i j : Fin k}
    (h : i ≠ j) : ⟪e i, e j⟫_ℝ = 0 := by
  have := (orthonormal_iff_ite.1 he) i j
  simpa [h] using this

/-- **The one-prism estimate.** If `E = (e_i)` and `F = (f_j)` are orthonormal triples with
`e_j ⊥ f_j` and total residual `C = ∑_j ‖(I - P_E) f_j‖² < 1/2`, then every `f_j` has squared
overlap at least `1 - C` with some `e_i`. -/
theorem one_prism {e f : Fin 3 → E} (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (hp : ∀ j, ⟪e j, f j⟫_ℝ = 0) (hC : ∑ j, (1 - ∑ i, ⟪e i, f j⟫_ℝ ^ 2) < 1 / 2) (j : Fin 3) :
    ∃ i, 1 - ∑ j, (1 - ∑ i, ⟪e i, f j⟫_ℝ ^ 2) ≤ ⟪e i, f j⟫_ℝ ^ 2 := by
  set m : Fin 3 → Fin 3 → ℝ := fun i j => ⟪e i, f j⟫_ℝ with hm
  set r : Fin 3 → ℝ := fun j => 1 - ∑ i, m i j ^ 2 with hr
  have hr0 : ∀ j, 0 ≤ r j := fun j => by
    have := bessel_fin he (inner_self_of_orthonormal hf j)
    simp only [hr, hm]; linarith
  have hprod : ∀ j k, j ≠ k → (∑ i, m i j * m i k) ^ 2 ≤ r j * r k := by
    intro j k hjk
    have h1 := resid_inner he (f j) (f k)
    have h2 := resid_inner he (f j) (f j)
    have h3 := resid_inner he (f k) (f k)
    rw [inner_of_orthonormal hf hjk] at h1
    rw [inner_self_of_orthonormal hf] at h2 h3
    have hcs := real_inner_mul_inner_self_le (f j - ∑ a, ⟪e a, f j⟫_ℝ • e a)
      (f k - ∑ a, ⟪e a, f k⟫_ℝ • e a)
    rw [h1, h2, h3] at hcs
    simp only [hr, hm, sq]
    nlinarith [hcs]
  have hcol : ∀ j, ∑ i, m i j ^ 2 = 1 - r j := fun j => by simp only [hr]; ring
  have key : ∀ {j k l : Fin 3}, j ≠ k → j ≠ l → k ≠ l → ∃ i, 1 - ∑ i, r i ≤ m i j ^ 2 :=
    fun hjk hjl hkl => prism_col m r hp hcol hr0 hprod hC hjk hjl hkl
  fin_cases j
  · exact key (j := 0) (k := 1) (l := 2) (by decide) (by decide) (by decide)
  · exact key (j := 1) (k := 0) (l := 2) (by decide) (by decide) (by decide)
  · exact key (j := 2) (k := 0) (l := 1) (by decide) (by decide) (by decide)

/-! ## Chaining two lines -/

/-- `cos(θ₁ + θ₂) ≤ |⟪u, w⟫|` for unit vectors making angles `θ₁, θ₂` with a unit vector `v`. -/
theorem chain_overlap {u v w : E} (hu : ⟪u, u⟫_ℝ = 1) (hv : ⟪v, v⟫_ℝ = 1)
    (hw : ⟪w, w⟫_ℝ = 1) :
    |⟪u, v⟫_ℝ| * |⟪w, v⟫_ℝ| - √(1 - ⟪u, v⟫_ℝ ^ 2) * √(1 - ⟪w, v⟫_ℝ ^ 2) ≤ |⟪u, w⟫_ℝ| := by
  set α := ⟪u, v⟫_ℝ with hα
  set β := ⟪w, v⟫_ℝ with hβ
  have hvu : ⟪v, u⟫_ℝ = α := real_inner_comm u v
  have hvw : ⟪v, w⟫_ℝ = β := real_inner_comm w v
  have hwu : ⟪w, u⟫_ℝ = ⟪u, w⟫_ℝ := real_inner_comm u w
  have e1 : ⟪u - α • v, w - β • v⟫_ℝ = ⟪u, w⟫_ℝ - α * β := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hv, hvw, ← hα]
    ring
  have e2 : ⟪u - α • v, u - α • v⟫_ℝ = 1 - α ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hv, hvu, hu, ← hα]
    ring
  have e3 : ⟪w - β • v, w - β • v⟫_ℝ = 1 - β ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hv, hvw, hw, ← hβ]
    ring
  have hcs := real_inner_mul_inner_self_le (u - α • v) (w - β • v)
  rw [e1, e2, e3] at hcs
  have hA : 0 ≤ 1 - α ^ 2 := by rw [← e2]; exact real_inner_self_nonneg
  have habs : |⟪u, w⟫_ℝ - α * β| ≤ √(1 - α ^ 2) * √(1 - β ^ 2) := by
    rw [← Real.sqrt_mul hA]
    exact Real.abs_le_sqrt (by rw [sq]; exact hcs)
  rw [← abs_mul]
  have := abs_sub_abs_le_abs_sub (α * β) ⟪u, w⟫_ℝ
  rw [abs_sub_comm] at this
  linarith [abs_sub_abs_le_abs_sub (α * β) ⟪u, w⟫_ℝ, abs_sub_comm (α * β) ⟪u, w⟫_ℝ]

end Vectors

/-- **Angles adding up to less than `π/4`, algebraically.** If `cᵢ² + sᵢ² = 1` (`cᵢ, sᵢ ≥ 0`)
and `√2 s₁ + s₂ < c₂` (that is, `θ₁ < π/4 - θ₂`), then `cos(θ₁ + θ₂) = c₁c₂ - s₁s₂` is positive
with square `> 1/2`. -/
theorem overlap_half {c1 s1 c2 s2 : ℝ} (hc1 : 0 ≤ c1) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (h1 : c1 ^ 2 + s1 ^ 2 = 1) (h2 : c2 ^ 2 + s2 ^ 2 = 1) (h : √2 * s1 + s2 < c2) :
    0 < c1 * c2 - s1 * s2 ∧ 1 / 2 < (c1 * c2 - s1 * s2) ^ 2 := by
  have hr2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < √2 := by positivity
  have hY : √2 * s1 < c2 - s2 := by linarith
  have hY0 : 0 ≤ √2 * s1 := by positivity
  have hYsq : (√2 * s1) ^ 2 < (c2 - s2) ^ 2 := pow_lt_pow_left₀ hY hY0 two_ne_zero
  have hXsq : (c2 + s2) ^ 2 < (√2 * c1) ^ 2 := by
    rw [mul_pow, hr2] at hYsq ⊢
    nlinarith
  have hX : c2 + s2 < √2 * c1 := lt_of_pow_lt_pow_left₀ 2 (by positivity) hXsq
  have hc2 : 0 < c2 := by linarith
  have key : 2 * √2 * (c1 * c2 - s1 * s2) - 2 * (c2 ^ 2 + s2 ^ 2) =
      (√2 * c1 - (c2 + s2)) * (2 * c2) + ((c2 - s2) - √2 * s1) * (2 * s2) := by ring
  rw [h2] at key
  have hpos : 0 < (√2 * c1 - (c2 + s2)) * (2 * c2) :=
    mul_pos (by linarith) (by linarith)
  have hnn : 0 ≤ ((c2 - s2) - √2 * s1) * (2 * s2) := mul_nonneg (by linarith) (by linarith)
  have hgt : 1 < √2 * (c1 * c2 - s1 * s2) := by nlinarith
  have ht : 0 < c1 * c2 - s1 * s2 := by
    by_contra hn
    push_neg at hn
    nlinarith
  refine ⟨ht, ?_⟩
  have e : (√2 * (c1 * c2 - s1 * s2)) ^ 2 = 2 * (c1 * c2 - s1 * s2) ^ 2 := by
    rw [mul_pow, hr2]
  have : 1 < (√2 * (c1 * c2 - s1 * s2)) ^ 2 := by nlinarith
  linarith

/-! ## The Frobenius triangle inequality -/

section Frobenius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The residual `(I - P_b) z` of `z` after projecting onto the span of `b`. -/
def resid (b : Fin 3 → E) (z : E) : E := z - ∑ k, ⟪b k, z⟫_ℝ • b k

theorem resid_add (b : Fin 3 → E) (y z : E) : resid b (y + z) = resid b y + resid b z := by
  simp only [resid, inner_add_right, add_smul, Finset.sum_add_distrib]
  abel

theorem resid_sum_smul (b : Fin 3 → E) (c : Fin 3 → ℝ) (y : Fin 3 → E) :
    resid b (∑ j, c j • y j) = ∑ j, c j • resid b (y j) := by
  simp only [resid, inner_sum, real_inner_smul_right, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, smul_smul, Finset.sum_smul]
  congr 1
  exact Finset.sum_comm

theorem resid_inner_self {b : Fin 3 → E} (hb : Orthonormal ℝ b) (z : E) :
    ⟪resid b z, resid b z⟫_ℝ = ⟪z, z⟫_ℝ - ∑ k, ⟪b k, z⟫_ℝ ^ 2 := by
  rw [resid, resid_inner hb z z]
  simp only [sq]

theorem resid_inner_self_le {b : Fin 3 → E} (hb : Orthonormal ℝ b) (z : E) :
    ⟪resid b z, resid b z⟫_ℝ ≤ ⟪z, z⟫_ℝ := by
  rw [resid_inner_self hb]
  have : 0 ≤ ∑ k, ⟪b k, z⟫_ℝ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  linarith

/-- Minkowski's inequality for three vectors in each of two families. -/
theorem sum_inner_add_le (p q : Fin 3 → E) :
    ∑ i, ⟪p i + q i, p i + q i⟫_ℝ ≤
      (√(∑ i, ⟪p i, p i⟫_ℝ) + √(∑ i, ⟪q i, q i⟫_ℝ)) ^ 2 := by
  have hP : 0 ≤ ∑ i, ⟪p i, p i⟫_ℝ := Finset.sum_nonneg fun i _ => real_inner_self_nonneg
  have hQ : 0 ≤ ∑ i, ⟪q i, q i⟫_ℝ := Finset.sum_nonneg fun i _ => real_inner_self_nonneg
  have hcs : ∑ i, ‖p i‖ * ‖q i‖ ≤ √(∑ i, ⟪p i, p i⟫_ℝ) * √(∑ i, ⟪q i, q i⟫_ℝ) := by
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖p i‖) (fun i => ‖q i‖)
    simpa only [← real_inner_self_eq_norm_sq] using this
  have hterm : ∀ i, ⟪p i + q i, p i + q i⟫_ℝ =
      ⟪p i, p i⟫_ℝ + 2 * ⟪p i, q i⟫_ℝ + ⟪q i, q i⟫_ℝ := fun i => by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm (p i) (q i)]
    ring
  have hle : ∑ i, ⟪p i, q i⟫_ℝ ≤ ∑ i, ‖p i‖ * ‖q i‖ :=
    Finset.sum_le_sum fun i _ => real_inner_le_norm _ _
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_sq, Real.sq_sqrt hP, Real.sq_sqrt hQ]
  nlinarith

end Frobenius

/-- **Schur product of two Gram matrices.** `∑_{j,j'} ⟪h_j, h_j'⟫ ⟪g_j, g_j'⟫ ≥ 0`. -/
theorem schur_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (h : Fin 3 → E) (g : Fin 3 → EuclideanSpace ℝ ι) :
    0 ≤ ∑ j, ∑ j', ⟪h j, h j'⟫_ℝ * ⟪g j, g j'⟫_ℝ := by
  have hg : ∀ j j', ⟪g j, g j'⟫_ℝ = ∑ m, g j m * g j' m := by
    intro j j'
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have e : ∀ m, ⟪∑ j, g j m • h j, ∑ j, g j m • h j⟫_ℝ =
      ∑ j, ∑ j', ⟪h j, h j'⟫_ℝ * (g j m * g j' m) := by
    intro m
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [real_inner_comm (h j) (h j')]
    ring
  have hrw : ∑ j, ∑ j', ⟪h j, h j'⟫_ℝ * ⟪g j, g j'⟫_ℝ =
      ∑ m, ⟪∑ j, g j m • h j, ∑ j, g j m • h j⟫_ℝ := by
    simp only [e, hg, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans Finset.sum_comm
  rw [hrw]
  exact Finset.sum_nonneg fun m _ => real_inner_self_nonneg

section Euclid

variable {ι : Type*} [Fintype ι]

/-- **The Schur step.** `∑_i ‖(I - P_B) P_A x_i‖² ≤ ‖(I - P_B) P_A‖² = ∑_j ‖(I - P_B) a_j‖²`. -/
theorem schur_step {a b x : Fin 3 → EuclideanSpace ℝ ι}
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) (hx : Orthonormal ℝ x) :
    ∑ i, ⟪resid b (∑ j, ⟪a j, x i⟫_ℝ • a j), resid b (∑ j, ⟪a j, x i⟫_ℝ • a j)⟫_ℝ ≤
      ∑ i, (1 - ∑ j, ⟪a j, b i⟫_ℝ ^ 2) := by
  set g : Fin 3 → EuclideanSpace ℝ ι := fun j => resid b (a j) with hgdef
  set h : Fin 3 → EuclideanSpace ℝ ι := fun j => resid x (a j) with hhdef
  have hS := schur_nonneg h g
  have hhh : ∀ j j', ⟪h j, h j'⟫_ℝ =
      (if j = j' then 1 else 0) - ∑ i, ⟪a j, x i⟫_ℝ * ⟪a j', x i⟫_ℝ := by
    intro j j'
    simp only [hhdef, resid]
    rw [resid_inner hx, (orthonormal_iff_ite.1 ha) j j']
    simp only [real_inner_comm (a _) (x _)]
  have hggd : ∀ j, ⟪g j, g j⟫_ℝ = 1 - ∑ k, ⟪a j, b k⟫_ℝ ^ 2 := by
    intro j
    simp only [hgdef]
    rw [resid_inner_self hb, inner_self_of_orthonormal ha]
    simp only [real_inner_comm (a _) (b _)]
  have hlhs : ∀ i, ⟪resid b (∑ j, ⟪a j, x i⟫_ℝ • a j),
      resid b (∑ j, ⟪a j, x i⟫_ℝ • a j)⟫_ℝ =
      ∑ j, ∑ j', ⟪a j, x i⟫_ℝ * ⟪a j', x i⟫_ℝ * ⟪g j, g j'⟫_ℝ := by
    intro i
    rw [resid_sum_smul]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hgdef]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [real_inner_comm (resid b (a j)) (resid b (a j'))]
    ring
  simp only [hlhs]
  simp only [hhh, hggd, Fin.sum_univ_three, Fin.isValue] at hS ⊢
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at hS
  nlinarith [hS, hggd 0, hggd 1, hggd 2]

/-- **The Frobenius triangle inequality of Appendix A.**
`‖(I - P_B) P_X‖² ≤ (‖(I - P_A) P_B‖ + ‖(I - P_A) P_X‖)²`. -/
theorem frob_bound {a b x : Fin 3 → EuclideanSpace ℝ ι}
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) (hx : Orthonormal ℝ x) :
    ∑ i, (1 - ∑ k, ⟪b k, x i⟫_ℝ ^ 2) ≤
      (√(∑ i, (1 - ∑ j, ⟪a j, b i⟫_ℝ ^ 2)) + √(∑ i, (1 - ∑ j, ⟪a j, x i⟫_ℝ ^ 2))) ^ 2 := by
  set y : Fin 3 → EuclideanSpace ℝ ι := fun i => ∑ j, ⟪a j, x i⟫_ℝ • a j with hy
  have h1 : ∀ i, 1 - ∑ k, ⟪b k, x i⟫_ℝ ^ 2 = ⟪resid b (x i), resid b (x i)⟫_ℝ := by
    intro i; rw [resid_inner_self hb, inner_self_of_orthonormal hx]
  have h2 : ∀ i, resid b (x i) = resid b (y i) + resid b (resid a (x i)) := by
    intro i
    rw [← resid_add]
    congr 1
    simp only [hy, resid]
    abel
  have hS : ∑ i, ⟪resid b (y i), resid b (y i)⟫_ℝ ≤ ∑ i, (1 - ∑ j, ⟪a j, b i⟫_ℝ ^ 2) :=
    schur_step ha hb hx
  have hZ : ∑ i, ⟪resid b (resid a (x i)), resid b (resid a (x i))⟫_ℝ ≤
      ∑ i, (1 - ∑ j, ⟪a j, x i⟫_ℝ ^ 2) := by
    refine Finset.sum_le_sum fun i _ => (resid_inner_self_le hb _).trans (le_of_eq ?_)
    rw [resid_inner_self ha, inner_self_of_orthonormal hx]
  calc ∑ i, (1 - ∑ k, ⟪b k, x i⟫_ℝ ^ 2)
      = ∑ i, ⟪resid b (y i) + resid b (resid a (x i)),
          resid b (y i) + resid b (resid a (x i))⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h1, h2]
    _ ≤ _ := sum_inner_add_le _ _
    _ ≤ _ := by
        gcongr

/-- **Appendix A (the two-prism estimate).** Let `A = (a_j)`, `B = (b_i)`, `X = (x_i)` be
orthonormal triples with `a_i ⊥ b_i` and `b_i ⊥ x_i`, and loss
`L = ∑_i (1 - ∑_j ⟪a_j, b_i⟫²) + ∑_i (1 - ∑_j ⟪a_j, x_i⟫²) ≤ 5/43`. Then every `x_i` has a
unique palette index `j` with squared overlap `⟪a_j, x_i⟫² > 1/2`. -/
theorem two_prism {a b x : Fin 3 → EuclideanSpace ℝ ι}
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) (hx : Orthonormal ℝ x)
    (hab : ∀ i, ⟪a i, b i⟫_ℝ = 0) (hbx : ∀ i, ⟪b i, x i⟫_ℝ = 0)
    (hL : ∑ i, (1 - ∑ j, ⟪a j, b i⟫_ℝ ^ 2) + ∑ i, (1 - ∑ j, ⟪a j, x i⟫_ℝ ^ 2) ≤ 5 / 43)
    (i : Fin 3) : ∃! j, 1 / 2 < ⟪a j, x i⟫_ℝ ^ 2 := by
  set LB := ∑ i, (1 - ∑ j, ⟪a j, b i⟫_ℝ ^ 2) with hLBdef
  set LX := ∑ i, (1 - ∑ j, ⟪a j, x i⟫_ℝ ^ 2) with hLXdef
  have hLB : 0 ≤ LB := Finset.sum_nonneg fun i _ => by
    have := bessel_fin ha (inner_self_of_orthonormal hb i); linarith
  have hLX : 0 ≤ LX := Finset.sum_nonneg fun i _ => by
    have := bessel_fin ha (inner_self_of_orthonormal hx i); linarith
  set A := √LB with hAdef
  set Bv := √LX with hBdef
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ Bv := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = LB := Real.sq_sqrt hLB
  have hB2 : Bv ^ 2 = LX := Real.sq_sqrt hLX
  have hconst := two_prism_lt_one (a := A) (b := Bv) (by rw [hA2, hB2]; exact hL)
  have hCBX := frob_bound ha hb hx
  rw [← hAdef, ← hBdef] at hCBX
  have hsum2 : (A + Bv) ^ 2 < 1 / 2 := by nlinarith [sq_nonneg (A - Bv)]
  obtain ⟨k, hk⟩ := one_prism hb hx hbx (by linarith) i
  obtain ⟨j, hj⟩ := one_prism ha hb hab (by nlinarith) k
  have hu : ∀ {e : Fin 3 → EuclideanSpace ℝ ι}, Orthonormal ℝ e → ∀ t, ⟪e t, e t⟫_ℝ = 1 :=
    fun he t => inner_self_of_orthonormal he t
  have hjx : 1 / 2 < ⟪a j, x i⟫_ℝ ^ 2 := by
    have hch := chain_overlap (hu hx i) (hu hb k) (hu ha j)
    set α := ⟪x i, b k⟫_ℝ with hα
    set β := ⟪a j, b k⟫_ℝ with hβ
    have hα' : ⟪b k, x i⟫_ℝ = α := real_inner_comm _ _
    rw [hα'] at hk
    have hα1 : α ^ 2 ≤ 1 := by
      have := real_inner_mul_inner_self_le (x i) (b k)
      rw [hu hx i, hu hb k] at this; nlinarith
    have hβ1 : β ^ 2 ≤ 1 := by
      have := real_inner_mul_inner_self_le (a j) (b k)
      rw [hu ha j, hu hb k] at this; nlinarith
    set s1 := √(1 - α ^ 2) with hs1
    set s2 := √(1 - β ^ 2) with hs2
    have hs1sq : s1 ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by linarith)
    have hs2sq : s2 ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (by linarith)
    have hs10 : 0 ≤ s1 := Real.sqrt_nonneg _
    have hs20 : 0 ≤ s2 := Real.sqrt_nonneg _
    have hs1le : s1 ≤ A + Bv := by
      rw [hs1]
      calc √(1 - α ^ 2) ≤ √((A + Bv) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = A + Bv := Real.sqrt_sq (by linarith)
    have hs2le : s2 ≤ A := by
      rw [hs2]
      calc √(1 - β ^ 2) ≤ √(A ^ 2) := Real.sqrt_le_sqrt (by rw [hA2]; linarith)
        _ = A := Real.sqrt_sq hA0
    have hc1 : |α| ^ 2 + s1 ^ 2 = 1 := by rw [sq_abs, hs1sq]; ring
    have hc2 : |β| ^ 2 + s2 ^ 2 = 1 := by rw [sq_abs, hs2sq]; ring
    have hr0 : 0 ≤ √2 := Real.sqrt_nonneg 2
    have hcond : √2 * s1 + s2 < |β| := by
      have hle : √2 * s1 + s2 ≤ (1 + √2) * A + √2 * Bv := by
        have := mul_le_mul_of_nonneg_left hs1le hr0
        linarith
      have hsq : (√2 * s1 + s2) ^ 2 < |β| ^ 2 := by
        have h0 : 0 ≤ √2 * s1 + s2 := by positivity
        have : (√2 * s1 + s2) ^ 2 ≤ ((1 + √2) * A + √2 * Bv) ^ 2 :=
          pow_le_pow_left₀ h0 hle 2
        have hs2A : s2 ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hs20 hs2le 2
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) hsq
    obtain ⟨hpos, hhalf⟩ := overlap_half (abs_nonneg α) hs10 hs20 hc1 hc2 hcond
    have hle : |α| * |β| - s1 * s2 ≤ |⟪x i, a j⟫_ℝ| := hch
    have hsq : (|α| * |β| - s1 * s2) ^ 2 ≤ |⟪x i, a j⟫_ℝ| ^ 2 :=
      pow_le_pow_left₀ hpos.le hle 2
    rw [sq_abs, real_inner_comm] at hsq
    linarith
  refine ⟨j, hjx, fun j' hj' => ?_⟩
  by_contra hne
  have hB := bessel_fin ha (hu hx i)
  have h2 := Finset.sum_le_univ_sum_of_nonneg (s := ({j', j} : Finset (Fin 3)))
    (f := fun t : Fin 3 => ⟪a t, x i⟫_ℝ ^ 2) (fun t => sq_nonneg _)
  rw [Finset.sum_pair hne] at h2
  linarith

end Euclid


/-! ## The copies of the gadget -/

section Gadget

variable {W : Type*} {C : Type*} [Fintype C] [DecidableEq C]

/-- The loss of the copy `c` of the gadget of Theorem 7.3:
`∑_{y ∈ B ∪ X} (1 - ∑_j A(y, a_j)²)` (`1 - ‖P_A y‖²` summed over the six copy vertices). -/
def copyLoss (A : Matrix (GVert C) (GVert C) ℝ) (c : C) : ℝ :=
  ∑ s : Fin 2, ∑ i : Fin 3, (1 - ∑ j : Fin 3, A (.inr (c, s, i)) (.inl j) ^ 2)

/-- The objective is `T = 6|C|` minus the total loss of the copies. -/
theorem gadgetObjective_eq_sub (A : Matrix (GVert C) (GVert C) ℝ) :
    gadgetObjective A = 6 * Fintype.card C - ∑ c, copyLoss A c := by
  have h : ∀ c, ∑ p : Fin 2 × Fin 3, ∑ j : Fin 3, A (.inr (c, p)) (.inl j) ^ 2 =
      6 - copyLoss A c := by
    intro c
    simp only [copyLoss, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  rw [gadgetObjective, Fintype.sum_prod_type]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Bessel's inequality on one row of a feasible correction of the gadget. -/
theorem gadget_row_le {H : SimpleGraph W} {own : C → W} {A : Matrix (GVert C) (GVert C) ℝ}
    (hA : Feasible (gadgetGraph H own) A) (y : C × Fin 2 × Fin 3) :
    ∑ j : Fin 3, A (.inr y) (.inl j) ^ 2 ≤ 1 := by
  obtain ⟨w, hu, hoff, horth⟩ := gadget_gram hA
  have hb : Orthonormal ℝ (fun j : Fin 3 => w (.inl j)) := by
    refine orthonormal_iff_ite.2 fun j j' => ?_
    split_ifs with h
    · subst h; exact hu _
    · exact horth _ _ (fun h' => h (Sum.inl_injective h')) h
  have := bessel_fin hb (hu (.inr y))
  refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) this
  rw [← hoff _ _ Sum.inr_ne_inl, real_inner_comm]

theorem copyLoss_nonneg {H : SimpleGraph W} {own : C → W} {A : Matrix (GVert C) (GVert C) ℝ}
    (hA : Feasible (gadgetGraph H own) A) (c : C) : 0 ≤ copyLoss A c :=
  Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => by
    have := gadget_row_le hA (c, s, i); linarith

/-- **Appendix A for the gadget.** A copy with loss at most `5/43` has a unique palette index
`j` with `A(x₁, a_j)² > 1/2` (`x₁` is the vertex `inr (c, 1, 0)`). -/
theorem gadget_two_prism {H : SimpleGraph W} {own : C → W}
    {A : Matrix (GVert C) (GVert C) ℝ} (hA : Feasible (gadgetGraph H own) A) (c : C)
    (hc : copyLoss A c ≤ 5 / 43) :
    ∃! j : Fin 3, 1 / 2 < A (.inr (c, 1, 0)) (.inl j) ^ 2 := by
  obtain ⟨w, hu, hoff, horth⟩ := gadget_gram hA
  have hon : ∀ f : Fin 3 → GVert C, Function.Injective f →
      (∀ i i', i ≠ i' → gCons H own (f i) (f i')) → Orthonormal ℝ (fun i => w (f i)) := by
    intro f hf hg
    refine orthonormal_iff_ite.2 fun i i' => ?_
    split_ifs with h
    · subst h; exact hu _
    · exact horth _ _ (fun h' => h (hf h')) (hg i i' h)
  have ha : Orthonormal ℝ (fun j : Fin 3 => w (.inl j)) :=
    hon (fun j => .inl j) Sum.inl_injective (fun i i' h => h)
  have hb : Orthonormal ℝ (fun i : Fin 3 => w (.inr (c, 0, i))) :=
    hon (fun i => .inr (c, 0, i)) (fun i i' h => by simpa using h)
      (fun i i' h => Or.inl ⟨rfl, rfl, h⟩)
  have hx : Orthonormal ℝ (fun i : Fin 3 => w (.inr (c, 1, i))) :=
    hon (fun i => .inr (c, 1, i)) (fun i i' h => by simpa using h)
      (fun i i' h => Or.inl ⟨rfl, rfl, h⟩)
  have hab : ∀ i : Fin 3, ⟪w (.inl i), w (.inr (c, 0, i))⟫_ℝ = 0 :=
    fun i => horth _ _ Sum.inl_ne_inr ⟨rfl, rfl⟩
  have hbx : ∀ i : Fin 3, ⟪w (.inr (c, 0, i)), w (.inr (c, 1, i))⟫_ℝ = 0 :=
    fun i => horth _ _ (by simp) (Or.inr (Or.inl ⟨rfl, by decide, rfl⟩))
  have hval : ∀ (s : Fin 2) (i j : Fin 3),
      ⟪w (.inl j), w (.inr (c, s, i))⟫_ℝ = A (.inr (c, s, i)) (.inl j) := fun s i j => by
    rw [real_inner_comm, hoff _ _ Sum.inr_ne_inl]
  have hL : ∑ i : Fin 3, (1 - ∑ j : Fin 3, ⟪w (.inl j), w (.inr (c, 0, i))⟫_ℝ ^ 2) +
      ∑ i : Fin 3, (1 - ∑ j : Fin 3, ⟪w (.inl j), w (.inr (c, 1, i))⟫_ℝ ^ 2) ≤ 5 / 43 := by
    simp only [hval]
    rw [copyLoss, Fin.sum_univ_two] at hc
    exact hc
  have := two_prism ha hb hx hab hbx hL 0
  simpa only [hval] using this

end Gadget

end PSDPowered
