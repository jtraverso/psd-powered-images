/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.PolyStar

/-!
# Analytic tools for the cycle obstruction (Paper III, §4.2)

* `PSDPowered.cycle_scalar`: for `0 < r < 1`, `A₀ < B` and `C > 0` there is `t ∈ (0, 1)` with
  `t^{1/r} C < ((1 - t) A₀^r + t B^r)^{1/r} - A₀` (the closing magnitude grows like `t^{1/r}`,
  the path magnitude linearly).
* `PSDPowered.chain_ineq`: for unit vectors `u₀, …, u_m` (`m ≥ 2`) whose only possibly
  non-orthogonal pairs are consecutive or `{0, m}`, and any reals `z`,
  `∑_{i<m} |z_i z_{i+1}| |⟪u_i, u_{i+1}⟫| ≤ (∑_{i≤m} z_i²)/2 + |z₀ z_m| |⟪u₀, u_m⟫|`.
  This is the quadratic form of `I + A` at a sign-adapted test vector (switching along the
  path).
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace PSDPowered

/-- The scalar inequality of the cycle obstruction. -/
theorem cycle_scalar {r A0 B C : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hA0 : 0 < A0) (hB : A0 < B)
    (hC : 0 < C) : ∃ t, 0 < t ∧ t < 1 ∧
      t ^ (1 / r) * C < ((1 - t) * A0 ^ r + t * B ^ r) ^ (1 / r) - A0 := by
  set p := 1 / r with hpdef
  have hp : 1 < p := by rw [hpdef, lt_div_iff₀ hr0]; linarith
  set u0 := A0 ^ r with hu0def
  have hu0 : 0 < u0 := Real.rpow_pos_of_pos hA0 r
  have hBr : u0 < B ^ r := Real.rpow_lt_rpow hA0.le hB hr0
  have hu0p : u0 ^ p = A0 := by
    rw [hu0def, hpdef, ← Real.rpow_mul hA0.le, mul_one_div_cancel hr0.ne', Real.rpow_one]
  set K := p * u0 ^ (p - 1) * (B ^ r - u0) with hKdef
  have hK : 0 < K := by
    have : 0 < B ^ r - u0 := sub_pos.2 hBr
    have : 0 < u0 ^ (p - 1) := Real.rpow_pos_of_pos hu0 _
    have : 0 < p := by linarith
    positivity
  have htan : ∀ t, 0 ≤ t → t ≤ 1 → K * t ≤ ((1 - t) * A0 ^ r + t * B ^ r) ^ p - A0 := by
    intro t ht0 ht1
    have hBr0 : 0 ≤ B ^ r := (Real.rpow_pos_of_pos (hA0.trans hB) r).le
    have hu : 0 ≤ (1 - t) * A0 ^ r + t * B ^ r := by
      have : 0 ≤ 1 - t := by linarith
      positivity
    have h := tangent_le hu0 hu hp.le
    have e : (1 - t) * A0 ^ r + t * B ^ r - u0 = t * (B ^ r - u0) := by rw [hu0def]; ring
    rw [e, hu0p] at h
    have : K * t = p * u0 ^ (p - 1) * (t * (B ^ r - u0)) := by rw [hKdef]; ring
    linarith
  set q := p - 1 with hqdef
  have hq : 0 < q := by linarith
  set t0 := (K / (2 * C)) ^ (1 / q) with ht0def
  have ht0pos : 0 < t0 := Real.rpow_pos_of_pos (by positivity) _
  set t := min (1 / 2 : ℝ) t0 with htdef
  have htpos : 0 < t := lt_min (by norm_num) ht0pos
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have htq : t ^ q ≤ K / (2 * C) := by
    calc t ^ q ≤ t0 ^ q := Real.rpow_le_rpow htpos.le (min_le_right _ _) hq.le
      _ = K / (2 * C) := by
          rw [ht0def, ← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one]
  have htp : t ^ p = t * t ^ q := by
    rw [show p = 1 + q by rw [hqdef]; ring, Real.rpow_add htpos, Real.rpow_one]
  refine ⟨t, htpos, ht1, ?_⟩
  have h1 := htan t htpos.le ht1.le
  have htqC : t ^ q * C ≤ K / 2 := by
    calc t ^ q * C ≤ K / (2 * C) * C := mul_le_mul_of_nonneg_right htq hC.le
      _ = K / 2 := by field_simp
  calc t ^ p * C = t * (t ^ q * C) := by rw [htp]; ring
    _ ≤ t * (K / 2) := mul_le_mul_of_nonneg_left htqC htpos.le
    _ < K * t := by nlinarith
    _ ≤ _ := h1

/-- The sign of a real number (`1` for nonnegative). -/
def sgn (y : ℝ) : ℝ := if 0 ≤ y then 1 else -1

theorem sgn_mul_self (y : ℝ) : sgn y * y = |y| := by
  unfold sgn
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h)]; ring

theorem sgn_sq (y : ℝ) : sgn y ^ 2 = 1 := by unfold sgn; split_ifs <;> norm_num

/-- Signs switching a path: `s₀ = 1`, `s_{k+1} = -s_k sgn(c_k)`. -/
def signSeq (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => -signSeq c k * sgn (c k)

theorem signSeq_sq (c : ℕ → ℝ) (k : ℕ) : signSeq c k ^ 2 = 1 := by
  induction k with
  | zero => simp [signSeq]
  | succ k ih => rw [signSeq, neg_mul, neg_sq, mul_pow, ih, sgn_sq, one_mul]

theorem signSeq_succ (c : ℕ → ℝ) (k : ℕ) :
    signSeq c k * signSeq c (k + 1) * c k = -|c k| := by
  rw [signSeq]
  have h := signSeq_sq c k
  have h2 := sgn_mul_self (c k)
  calc signSeq c k * (-signSeq c k * sgn (c k)) * c k
      = -(signSeq c k ^ 2) * (sgn (c k) * c k) := by ring
    _ = -|c k| := by rw [h, h2]; ring

/-- Norm of a chain combination. -/
theorem chain_norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (u : ℕ → F)
    (ζ : ℕ → ℝ) {m : ℕ} (hm : 2 ≤ m) (hunit : ∀ i, i ≤ m → ⟪u i, u i⟫_ℝ = 1)
    (horth : ∀ i j, j ≤ m → i + 2 ≤ j → ¬ (i = 0 ∧ j = m) → ⟪u i, u j⟫_ℝ = 0) :
    ∀ k, k ≤ m →
      ⟪∑ i ∈ Finset.range (k + 1), ζ i • u i, ∑ i ∈ Finset.range (k + 1), ζ i • u i⟫_ℝ =
        ∑ i ∈ Finset.range (k + 1), ζ i ^ 2 +
          2 * ∑ i ∈ Finset.range k, ζ i * ζ (i + 1) * ⟪u i, u (i + 1)⟫_ℝ +
          (if k = m then 2 * ζ 0 * ζ m * ⟪u 0, u m⟫_ℝ else 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : (0 : ℕ) ≠ m := by omega
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, mul_zero, add_zero, if_neg h0, real_inner_smul_left,
      real_inner_smul_right, hunit 0 (by omega)]
    ring
  | succ k ih =>
    intro hk
    have hkm : k ≠ m := by omega
    have ih' := ih (by omega)
    rw [if_neg hkm, add_zero] at ih'
    set Y := ∑ i ∈ Finset.range (k + 1), ζ i • u i with hY
    have hcross : ⟪Y, u (k + 1)⟫_ℝ = ζ k * ⟪u k, u (k + 1)⟫_ℝ +
        (if k + 1 = m then ζ 0 * ⟪u 0, u m⟫_ℝ else 0) := by
      rw [hY, sum_inner, Finset.sum_range_succ]
      simp only [real_inner_smul_left]
      have hrest : ∑ i ∈ Finset.range k, ζ i * ⟪u i, u (k + 1)⟫_ℝ =
          if k + 1 = m then ζ 0 * ⟪u 0, u m⟫_ℝ else 0 := by
        split_ifs with h
        · rw [Finset.sum_eq_single 0]
          · rw [h]
          · intro i hi hi0
            rw [horth i (k + 1) hk (by simp at hi; omega) (fun h' => hi0 h'.1), mul_zero]
          · intro h0; simp at h0; omega
        · refine Finset.sum_eq_zero fun i hi => ?_
          rw [horth i (k + 1) hk (by simp at hi; omega) (fun h' => h h'.2), mul_zero]
      rw [hrest]; ring
    have hsplit : ∑ i ∈ Finset.range (k + 1 + 1), ζ i • u i = Y + ζ (k + 1) • u (k + 1) := by
      rw [Finset.sum_range_succ]
    rw [hsplit, inner_add_left, inner_add_right, inner_add_right, ih', real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, hunit (k + 1) hk,
      real_inner_comm Y (u (k + 1)), hcross, Finset.sum_range_succ (fun i => ζ i ^ 2) (k + 1),
      Finset.sum_range_succ (fun i => ζ i * ζ (i + 1) * ⟪u i, u (i + 1)⟫_ℝ) k]
    split_ifs with h
    · subst h; ring
    · ring

/-- **The chain inequality.** -/
theorem chain_ineq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (u : ℕ → F)
    (z : ℕ → ℝ) {m : ℕ} (hm : 2 ≤ m) (hunit : ∀ i, i ≤ m → ⟪u i, u i⟫_ℝ = 1)
    (horth : ∀ i j, j ≤ m → i + 2 ≤ j → ¬ (i = 0 ∧ j = m) → ⟪u i, u j⟫_ℝ = 0) :
    ∑ i ∈ Finset.range m, |z i| * |z (i + 1)| * |⟪u i, u (i + 1)⟫_ℝ| ≤
      (∑ i ∈ Finset.range (m + 1), z i ^ 2) / 2 + |z 0| * |z m| * |⟪u 0, u m⟫_ℝ| := by
  set c : ℕ → ℝ := fun i => ⟪u i, u (i + 1)⟫_ℝ
  set ζ : ℕ → ℝ := fun i => signSeq c i * |z i|
  have hn := chain_norm u ζ hm hunit horth m le_rfl
  rw [if_pos rfl] at hn
  have hnn := real_inner_self_nonneg (x := ∑ i ∈ Finset.range (m + 1), ζ i • u i)
  rw [hn] at hnn
  have hsq : ∀ i, ζ i ^ 2 = z i ^ 2 := fun i => by
    simp only [ζ, mul_pow, signSeq_sq, one_mul, sq_abs]
  have hpath : ∀ i, ζ i * ζ (i + 1) * ⟪u i, u (i + 1)⟫_ℝ =
      -(|z i| * |z (i + 1)| * |⟪u i, u (i + 1)⟫_ℝ|) := by
    intro i
    have := signSeq_succ c i
    simp only [c] at this
    calc ζ i * ζ (i + 1) * ⟪u i, u (i + 1)⟫_ℝ
        = (signSeq c i * signSeq c (i + 1) * ⟪u i, u (i + 1)⟫_ℝ) * (|z i| * |z (i + 1)|) := by
          simp only [ζ]; ring
      _ = _ := by rw [this]; ring
  have hclose : ζ 0 * ζ m * ⟪u 0, u m⟫_ℝ ≤ |z 0| * |z m| * |⟪u 0, u m⟫_ℝ| := by
    have h1 : |ζ 0 * ζ m * ⟪u 0, u m⟫_ℝ| = |z 0| * |z m| * |⟪u 0, u m⟫_ℝ| := by
      simp only [ζ, abs_mul, abs_abs]
      have hs : ∀ i, |signSeq c i| = 1 := fun i =>
        (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs, signSeq_sq])
      rw [hs, hs]; ring
    rw [← h1]; exact le_abs_self _
  simp only [hsq, hpath, Finset.sum_neg_distrib] at hnn
  linarith

end PSDPowered
