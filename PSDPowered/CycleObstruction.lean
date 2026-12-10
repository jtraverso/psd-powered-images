/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.CycleChain
public import PSDPowered.Forest

/-!
# Cycles obstruct convexity for `0 < r < 1` (Paper III, §4.2, necessity)

Let `v₀, …, v_m` (`m ≥ 2`) be distinct vertices with `v_k v_{k+1}` and `v_m v₀` edges of `G`.
Two explicit Gram realizations are used (`E_k` is the unit vector of `v_k` in `ℝ^V`):

* `x₀`: `w(v₀) = E₁`, `w(v_i) = (E_i - E_{i+1})/√2` for `1 ≤ i < m`, `w(v_m) = E_m`. The path
  magnitudes are `1/√2, 1/2, …, 1/2, 1/√2`, the closing magnitude is `0`, and the vectors are
  linearly dependent (the critical path of the paper).
* `x₁`: the same except `w(v_m) = α E_m + β ∑_{1 ≤ k < m} E_k` with `β = -1/m`,
  `α = √(1 - (m-1)/m²)`. The last path magnitude increases to `(α + 1/m)/√2 > 1/√2` and the
  closing magnitude becomes `1/m`.

All other vertices get their own unit vectors, so both points vanish off the cycle. Along
`(1 - t) x₀ + t x₁` the last path magnitude grows linearly while the closing magnitude is
`t^{1/r}/m = o(t)`; the chain inequality at the test vector `(1, √2, …, √2, 1)` gives
`√2 a ≤ 1 + c`, which fails for the `t` of `cycle_scalar`. This is the perturbation argument of
§4.2 with explicit vectors.

* `PSDPowered.not_convex_powerImage_of_cycle`: **§4.2, necessity** (for a cycle given by
  vertices).
* `PSDPowered.convex_powerImage_iff_isAcyclic`: **Theorem 4.1, row `0 < r < 1`.**
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

section Cycle

variable (v : ℕ → V) (m : ℕ)

/-- Lift an index family `W` on `0..m` to a family on `V` (own unit vector off the cycle). -/
def liftVec (W : ℕ → EuclideanSpace ℝ V) (p : V) : EuclideanSpace ℝ V :=
  if h : ∃ i, i ≤ m ∧ v i = p then W (Nat.find h) else EuclideanSpace.single p 1

variable {v m}

theorem liftVec_cycle (hinj : ∀ i j, i ≤ m → j ≤ m → v i = v j → i = j)
    (W : ℕ → EuclideanSpace ℝ V) {i : ℕ} (hi : i ≤ m) : liftVec v m W (v i) = W i := by
  have h : ∃ k, k ≤ m ∧ v k = v i := ⟨i, hi, rfl⟩
  rw [liftVec, dif_pos h]
  have hs := Nat.find_spec h
  rw [hinj _ _ hs.1 hi hs.2]

theorem liftVec_off (W : ℕ → EuclideanSpace ℝ V) {p : V} (hp : ∀ i, i ≤ m → v i ≠ p) :
    liftVec v m W p = EuclideanSpace.single p 1 := by
  rw [liftVec, dif_neg]
  rintro ⟨i, hi, h⟩; exact hp i hi h

/-- A vector supported on the coordinates `v k`, `k ∈ S`. -/
def SuppOn (v : ℕ → V) (X : EuclideanSpace ℝ V) (S : Finset ℕ) : Prop :=
  ∀ p, (∀ k ∈ S, p ≠ v k) → X p = 0

theorem inner_eq_zero_of_suppOn (hinj : ∀ i j, i ≤ m → j ≤ m → v i = v j → i = j)
    {X Y : EuclideanSpace ℝ V} {S T : Finset ℕ} (hX : SuppOn v X S) (hY : SuppOn v Y T)
    (hS : ∀ k ∈ S, k ≤ m) (hT : ∀ k ∈ T, k ≤ m) (hST : Disjoint S T) : ⟪X, Y⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : ∀ k ∈ S, p ≠ v k
  · simp [hX p hp]
  · push_neg at hp
    obtain ⟨k, hk, rfl⟩ := hp
    have : Y (v k) = 0 := hY _ fun k' hk' h => by
      have := hinj _ _ (hS k hk) (hT k' hk') h
      subst this
      exact Finset.disjoint_left.1 hST hk hk'
    simp [this]

theorem inner_single_of_suppOn {X : EuclideanSpace ℝ V} {S : Finset ℕ} (hX : SuppOn v X S)
    {p : V} (hp : ∀ k ∈ S, p ≠ v k) : ⟪X, EuclideanSpace.single p 1⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_single_right, hX p hp]; simp

theorem suppOn_single (k : ℕ) : SuppOn v (EuclideanSpace.single (v k) 1) {k} := by
  intro p hp
  have : p ≠ v k := hp k (Finset.mem_singleton_self k)
  simp [this]

theorem SuppOn.mono {X : EuclideanSpace ℝ V} {S T : Finset ℕ} (h : SuppOn v X S) (hST : S ⊆ T) :
    SuppOn v X T := fun p hp => h p fun k hk => hp k (hST hk)

theorem SuppOn.smul {X : EuclideanSpace ℝ V} {S : Finset ℕ} (h : SuppOn v X S) (a : ℝ) :
    SuppOn v (a • X) S := fun p hp => by simp [h p hp]

theorem SuppOn.add {X Y : EuclideanSpace ℝ V} {S : Finset ℕ} (hX : SuppOn v X S)
    (hY : SuppOn v Y S) : SuppOn v (X + Y) S := fun p hp => by simp [hX p hp, hY p hp]

theorem SuppOn.sub {X Y : EuclideanSpace ℝ V} {S : Finset ℕ} (hX : SuppOn v X S)
    (hY : SuppOn v Y S) : SuppOn v (X - Y) S := fun p hp => by simp [hX p hp, hY p hp]

theorem SuppOn.sum {ι : Type*} (s : Finset ι) {X : ι → EuclideanSpace ℝ V} {S : Finset ℕ}
    (h : ∀ i ∈ s, SuppOn v (X i) S) : SuppOn v (∑ i ∈ s, X i) S := fun p hp => by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi p hp

end Cycle

/-- Points of `Q_r(G)` from index families on a cycle. -/
theorem cycle_point (G : SimpleGraph V) {r : ℝ} (hr : 0 < r) {v : ℕ → V} {m : ℕ}
    (hinj : ∀ i j, i ≤ m → j ≤ m → v i = v j → i = j)
    (W : ℕ → EuclideanSpace ℝ V) (hunit : ∀ i, i ≤ m → ⟪W i, W i⟫_ℝ = 1)
    (horth : ∀ i j, i ≤ m → j ≤ m → i ≠ j → ¬ G.Adj (v i) (v j) → ⟪W i, W j⟫_ℝ = 0)
    (hoff : ∀ i, i ≤ m → ∀ p, (∀ k, k ≤ m → v k ≠ p) → ⟪W i, EuclideanSpace.single p 1⟫_ℝ = 0) :
    ∃ x ∈ powerImage G r, (∀ i j, i ≤ m → j ≤ m → ∀ h : G.Adj (v i) (v j),
        x ⟨s(v i, v j), G.mem_edgeSet.2 h⟩ = |⟪W i, W j⟫_ℝ| ^ r) ∧
      ∀ p q (h : G.Adj p q), (¬ ∃ i, i ≤ m ∧ v i = p) → x ⟨s(p, q), G.mem_edgeSet.2 h⟩ = 0 := by
  set w := liftVec v m W
  have hwc : ∀ i, i ≤ m → w (v i) = W i := fun i hi => liftVec_cycle hinj W hi
  have hwoff : ∀ p, (∀ i, i ≤ m → v i ≠ p) → w p = EuclideanSpace.single p 1 :=
    fun p hp => liftVec_off W hp
  have hw1 : ∀ p, ⟪w p, w p⟫_ℝ = 1 := by
    intro p
    by_cases hp : ∃ i, i ≤ m ∧ v i = p
    · obtain ⟨i, hi, rfl⟩ := hp; rw [hwc i hi, hunit i hi]
    · push_neg at hp
      rw [hwoff p hp]; simp
  have hoff' : ∀ p q, (∀ k, k ≤ m → v k ≠ p) → p ≠ q → ⟪w q, w p⟫_ℝ = 0 := by
    intro p q hp hpq
    rw [hwoff p hp]
    by_cases hq : ∃ i, i ≤ m ∧ v i = q
    · obtain ⟨i, hi, rfl⟩ := hq; rw [hwc i hi, hoff i hi p hp]
    · push_neg at hq
      rw [hwoff q hq, EuclideanSpace.inner_single_left]; simp [Ne.symm hpq]
  have hworth : ∀ p q, p ≠ q → ¬ G.Adj p q → ⟪w p, w q⟫_ℝ = 0 := by
    intro p q hpq hadj
    by_cases hp : ∃ i, i ≤ m ∧ v i = p
    · obtain ⟨i, hi, rfl⟩ := hp
      by_cases hq : ∃ j, j ≤ m ∧ v j = q
      · obtain ⟨j, hj, rfl⟩ := hq
        rw [hwc i hi, hwc j hj]
        exact horth i j hi hj (fun h => hpq (h ▸ rfl)) hadj
      · push_neg at hq
        exact hoff' q (v i) hq (Ne.symm hpq)
    · push_neg at hp
      rw [real_inner_comm]; exact hoff' p q hp hpq
  let x : G.edgeSet → ℝ := fun e => Sym2.lift ⟨fun p q => |⟪w p, w q⟫_ℝ| ^ r, fun p q => by
    dsimp only; rw [real_inner_comm]⟩ e.1
  refine ⟨x, mem_powerImage_of_unit G r hw1 hworth fun p q h => by simp [x], ?_, ?_⟩
  · intro i j hi hj h
    simp [x, hwc i hi, hwc j hj]
  · intro p q h hp
    push_neg at hp
    simp only [x, Sym2.lift_mk]
    rw [real_inner_comm, hoff' p q hp (G.ne_of_adj h), abs_zero, Real.zero_rpow hr.ne']

/-- Nonconsecutive pairs on the cycle `0, 1, …, m, 0`. -/
def Consec (m i j : ℕ) : Prop := j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = m) ∨ (i = m ∧ j = 0)

theorem rpow_inv_rpow' {r y : ℝ} (hr : 0 < r) (hy : 0 ≤ y) : (y ^ r) ^ (1 / r) = y := by
  rw [← Real.rpow_mul hy, mul_one_div_cancel hr.ne', Real.rpow_one]

/-- **§4.2, necessity.** A cycle `v₀ v₁ … v_m v₀` (`m ≥ 2`, distinct vertices) makes `Q_r(G)`
nonconvex for `0 < r < 1`. -/
theorem not_convex_powerImage_of_cycle (G : SimpleGraph V) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {v : ℕ → V} {m : ℕ} (hm : 2 ≤ m) (hinj : ∀ i j, i ≤ m → j ≤ m → v i = v j → i = j)
    (hadj : ∀ k, k < m → G.Adj (v k) (v (k + 1))) (hcl : G.Adj (v 0) (v m)) :
    ¬ Convex ℝ (powerImage G r) := by
  intro hconv
  -- basic vectors
  set E : ℕ → EuclideanSpace ℝ V := fun k => EuclideanSpace.single (v k) 1 with hEdef
  have hE1 : ∀ a, ⟪E a, E a⟫_ℝ = 1 := fun a => by simp [hEdef]
  have hE0 : ∀ a b, a ≤ m → b ≤ m → a ≠ b → ⟪E a, E b⟫_ℝ = 0 := by
    intro a b ha hb hab
    have : v b ≠ v a := fun h => hab (hinj _ _ ha hb h.symm)
    simp [hEdef, EuclideanSpace.inner_single_left, this]
  set s2 := Real.sqrt 2 with hs2
  have hs2sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2pos : 0 < s2 := Real.sqrt_pos.2 (by norm_num)
  set W0 : ℕ → EuclideanSpace ℝ V := fun i =>
    if i = 0 then E 1 else if i < m then (1 / s2) • (E i - E (i + 1)) else E m with hW0
  set g : EuclideanSpace ℝ V := ∑ k ∈ Finset.Ico 1 m, E k with hg
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set β : ℝ := -1 / m with hβ
  have hαarg : 0 ≤ 1 - ((m : ℝ) - 1) / (m : ℝ) ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  set α : ℝ := Real.sqrt (1 - ((m : ℝ) - 1) / (m : ℝ) ^ 2) with hα
  have hαsq : α ^ 2 = 1 - ((m : ℝ) - 1) / (m : ℝ) ^ 2 := Real.sq_sqrt hαarg
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  set W1 : ℕ → EuclideanSpace ℝ V := fun i => if i = m then α • E m + β • g else W0 i with hW1
  -- inner products with `g`
  have hEg : ∀ a, a ≤ m → ⟪E a, g⟫_ℝ = if 1 ≤ a ∧ a < m then 1 else 0 := by
    intro a ha
    rw [hg, inner_sum]
    have : ∀ k ∈ Finset.Ico 1 m, ⟪E a, E k⟫_ℝ = if a = k then 1 else 0 := by
      intro k hk
      have hk' : k ≤ m := by simp at hk; omega
      split_ifs with h
      · subst h; exact hE1 a
      · exact hE0 a k ha hk' h
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
    simp only [Finset.mem_Ico]
  have hgg : ⟪g, g⟫_ℝ = (m : ℝ) - 1 := by
    conv_lhs => rw [hg]
    rw [sum_inner]
    have : ∀ k ∈ Finset.Ico 1 m, ⟪E k, g⟫_ℝ = 1 := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      rw [hEg k (by omega), if_pos hk]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub (by omega)]; simp
  -- the two Gram families
  have hW0_0 : W0 0 = E 1 := by simp [hW0]
  have hW0_mid : ∀ i, 1 ≤ i → i < m → W0 i = (1 / s2) • (E i - E (i + 1)) := by
    intro i h1 h2; simp [hW0, show i ≠ 0 by omega, h2]
  have hW0_m : W0 m = E m := by simp [hW0, show m ≠ 0 by omega]
  have hW1_m : W1 m = α • E m + β • g := by simp [hW1]
  have hW1_ne : ∀ i, i ≠ m → W1 i = W0 i := by intro i h; simp [hW1, h]
  have hmid_inner : ∀ i, 1 ≤ i → i < m → ⟪(1 / s2) • (E i - E (i + 1)),
      (1 / s2) • (E i - E (i + 1))⟫_ℝ = 1 := by
    intro i h1 h2
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, hE1, hE1, hE0 i (i + 1) (by omega) (by omega) (by omega),
      hE0 (i + 1) i (by omega) (by omega) (by omega)]
    field_simp
    linarith
  have hunit0 : ∀ i, i ≤ m → ⟪W0 i, W0 i⟫_ℝ = 1 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [hW0_0, hE1]
    rcases lt_or_eq_of_le hi with him | rfl
    · rw [hW0_mid i hi0 him]; exact hmid_inner i hi0 him
    · rw [hW0_m, hE1]
  have hunit1 : ∀ i, i ≤ m → ⟪W1 i, W1 i⟫_ℝ = 1 := by
    intro i hi
    by_cases him : i = m
    · subst him
      rw [hW1_m, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, hE1, hEg i le_rfl, real_inner_comm (E i) g, hEg i le_rfl, hgg]
      simp only [lt_irrefl, and_false, if_false]
      have hb2 : β ^ 2 * ((i : ℝ) - 1) = ((i : ℝ) - 1) / (i : ℝ) ^ 2 := by
        rw [hβ]; field_simp
      linear_combination hαsq + hb2
    · rw [hW1_ne i him]; exact hunit0 i hi
  -- supports
  set S0 : ℕ → Finset ℕ := fun i => if i = 0 then {1} else if i < m then {i, i + 1} else {m}
    with hS0
  have hsupp0 : ∀ i, i ≤ m → SuppOn v (W0 i) (S0 i) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [hW0_0]; simpa [hS0] using suppOn_single (v := v) 1
    rcases lt_or_eq_of_le hi with him | rfl
    · rw [hW0_mid i hi0 him]
      have : S0 i = {i, i + 1} := by simp [hS0, show i ≠ 0 by omega, him]
      rw [this]
      refine SuppOn.smul (SuppOn.sub ?_ ?_) _
      · exact (suppOn_single i).mono (by simp)
      · exact (suppOn_single (i + 1)).mono (by simp)
    · rw [hW0_m]
      have : S0 i = {i} := by simp [hS0, show i ≠ 0 by omega]
      rw [this]; exact suppOn_single i
  have hS0le : ∀ i, i ≤ m → ∀ k ∈ S0 i, k ≤ m := by
    intro i hi k hk
    simp only [hS0] at hk
    split_ifs at hk with h1 h2 <;> simp at hk <;> omega
  have hS0disj : ∀ i j, i ≤ m → j ≤ m → i ≠ j → ¬ Consec m i j → Disjoint (S0 i) (S0 j) := by
    intro i j hi hj hij hc
    simp only [Consec] at hc
    rw [Finset.disjoint_left]
    intro k hki hkj
    simp only [hS0] at hki hkj
    split_ifs at hki hkj <;> simp at hki hkj <;> omega
  have horth0 : ∀ i j, i ≤ m → j ≤ m → i ≠ j → ¬ Consec m i j → ⟪W0 i, W0 j⟫_ℝ = 0 :=
    fun i j hi hj hij hc => inner_eq_zero_of_suppOn hinj (hsupp0 i hi) (hsupp0 j hj)
      (hS0le i hi) (hS0le j hj) (hS0disj i j hi hj hij hc)
  have hsuppg : SuppOn v g (Finset.Icc 1 m) :=
    SuppOn.sum _ fun k hk => (suppOn_single k).mono (by
      intro a ha; simp at ha hk ⊢; omega)
  have hsupp1m : SuppOn v (W1 m) (Finset.Icc 1 m) := by
    rw [hW1_m]
    exact SuppOn.add (SuppOn.smul ((suppOn_single m).mono (by intro a ha; simp at ha ⊢; omega))
      _) (SuppOn.smul hsuppg _)
  have horth1 : ∀ i j, i ≤ m → j ≤ m → i ≠ j → ¬ Consec m i j → ⟪W1 i, W1 j⟫_ℝ = 0 := by
    -- the only new pairs are `(i, m)` with `1 ≤ i ≤ m - 2`
    have key : ∀ i, 1 ≤ i → i + 2 ≤ m → ⟪W0 i, W1 m⟫_ℝ = 0 := by
      intro i h1 h2
      rw [hW0_mid i h1 (by omega), hW1_m, real_inner_smul_left, inner_sub_left, inner_add_right,
        inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, hE0 i m (by omega) le_rfl (by omega),
        hE0 (i + 1) m (by omega) le_rfl (by omega), hEg i (by omega), hEg (i + 1) (by omega),
        if_pos ⟨h1, by omega⟩, if_pos ⟨by omega, by omega⟩]
      ring
    intro i j hi hj hij hc
    by_cases him : i = m
    · subst him
      rw [hW1_ne j (Ne.symm hij), real_inner_comm]
      have hj0 : j ≠ 0 := fun h => hc (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))
      have hjm : j + 2 ≤ i := by
        have : j + 1 ≠ i := fun h => hc (Or.inr (Or.inl h.symm))
        omega
      exact key j (by omega) hjm
    · by_cases hjm : j = m
      · subst hjm
        rw [hW1_ne i him]
        have hi0 : i ≠ 0 := fun h => hc (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))
        have him' : i + 2 ≤ j := by
          have : i + 1 ≠ j := fun h => hc (Or.inl h.symm)
          omega
        exact key i (by omega) him'
      · rw [hW1_ne i him, hW1_ne j hjm]; exact horth0 i j hi hj hij hc
  have hoff0 : ∀ i, i ≤ m → ∀ p, (∀ k, k ≤ m → v k ≠ p) →
      ⟪W0 i, EuclideanSpace.single p 1⟫_ℝ = 0 :=
    fun i hi p hp => inner_single_of_suppOn (hsupp0 i hi) fun k hk h =>
      hp k (hS0le i hi k hk) h.symm
  have hoff1 : ∀ i, i ≤ m → ∀ p, (∀ k, k ≤ m → v k ≠ p) →
      ⟪W1 i, EuclideanSpace.single p 1⟫_ℝ = 0 := by
    intro i hi p hp
    by_cases him : i = m
    · subst him
      exact inner_single_of_suppOn hsupp1m fun k hk h =>
        hp k (by simp at hk; omega) h.symm
    · rw [hW1_ne i him]; exact hoff0 i hi p hp
  -- adjacency of consecutive pairs
  have hconsec_adj : ∀ i j, i ≤ m → j ≤ m → Consec m i j → G.Adj (v i) (v j) := by
    intro i j hi hj hc
    rcases hc with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj i (by omega)
    · exact (hadj j (by omega)).symm
    · exact hcl
    · exact hcl.symm
  have hnadj : ∀ i j, i ≤ m → j ≤ m → ¬ G.Adj (v i) (v j) → ¬ Consec m i j :=
    fun i j hi hj h hc => h (hconsec_adj i j hi hj hc)
  obtain ⟨x0, hx0, hx0v, hx0off⟩ := cycle_point G hr0 hinj W0 hunit0
    (fun i j hi hj hij h => horth0 i j hi hj hij (hnadj i j hi hj h)) hoff0
  obtain ⟨x1, hx1, hx1v, hx1off⟩ := cycle_point G hr0 hinj W1 hunit1
    (fun i j hi hj hij h => horth1 i j hi hj hij (hnadj i j hi hj h)) hoff1
  -- the key inner products
  have hlast0 : ⟪W0 (m - 1), W0 m⟫_ℝ = -(1 / s2) := by
    rw [hW0_mid (m - 1) (by omega) (by omega), hW0_m, real_inner_smul_left, inner_sub_left,
      show m - 1 + 1 = m by omega, hE1, hE0 (m - 1) m (by omega) le_rfl (by omega)]
    ring
  have hlast1 : ⟪W1 (m - 1), W1 m⟫_ℝ = (β - α) / s2 := by
    rw [hW1_ne (m - 1) (by omega), hW0_mid (m - 1) (by omega) (by omega), hW1_m,
      real_inner_smul_left, inner_sub_left, show m - 1 + 1 = m by omega, inner_add_right,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, hE1, hE0 (m - 1) m (by omega) le_rfl (by omega),
      hEg (m - 1) (by omega), hEg m le_rfl, if_pos ⟨by omega, by omega⟩]
    simp only [lt_irrefl, and_false, if_false]
    ring
  have hclose0 : ⟪W0 0, W0 m⟫_ℝ = 0 := by
    rw [hW0_0, hW0_m, hE0 1 m (by omega) le_rfl (by omega)]
  have hclose1 : ⟪W1 0, W1 m⟫_ℝ = β := by
    rw [hW1_ne 0 (by omega), hW0_0, hW1_m, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hE0 1 m (by omega) le_rfl (by omega), hEg 1 (by omega),
      if_pos ⟨le_rfl, by omega⟩]
    ring
  have hfirst0 : ⟪W0 0, W0 1⟫_ℝ = 1 / s2 := by
    rw [hW0_0, hW0_mid 1 le_rfl (by omega), real_inner_smul_right, inner_sub_right, hE1,
      hE0 1 2 (by omega) (by omega) (by omega)]
    ring
  have hmid0 : ∀ i, 1 ≤ i → i + 2 ≤ m → ⟪W0 i, W0 (i + 1)⟫_ℝ = -(1 / 2) := by
    intro i h1 h2
    rw [hW0_mid i h1 (by omega), hW0_mid (i + 1) (by omega) (by omega), real_inner_smul_left,
      real_inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right, hE1,
      hE0 i (i + 1) (by omega) (by omega) (by omega), hE0 i (i + 1 + 1) (by omega) (by omega)
        (by omega), hE0 (i + 1) (i + 1 + 1) (by omega) (by omega) (by omega)]
    field_simp
    linarith
  -- the combination
  set B : ℝ := (α + 1 / m) / s2 with hBdef
  have hαB : 1 - 1 / (m : ℝ) < α := by
    have h1 : (1 - 1 / (m : ℝ)) ^ 2 < α ^ 2 := by
      rw [hαsq]
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      field_simp
      nlinarith
    have h0 : 0 ≤ 1 - 1 / (m : ℝ) := by
      rw [sub_nonneg, div_le_one hmpos]; exact_mod_cast (by omega : 1 ≤ m)
    nlinarith [sq_nonneg (1 - 1 / (m : ℝ) - α)]
  have hB : 1 / s2 < B := by
    rw [hBdef, div_lt_div_iff_of_pos_right hs2pos]; linarith
  obtain ⟨t, ht0, ht1, hkey⟩ := cycle_scalar hr0 hr1 (one_div_pos.2 hs2pos) hB
    (show 0 < 1 / (m : ℝ) / s2 by positivity)
  have hz := hconv hx0 hx1 (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring)
  obtain ⟨A, hA, hxA⟩ := hz
  obtain ⟨u', hu'1, hu'⟩ := exists_unit_gram hA
  have hcomb : ∀ i j, i ≤ m → j ≤ m → ∀ h : G.Adj (v i) (v j),
      |A (v i) (v j)| ^ r = (1 - t) * |⟪W0 i, W0 j⟫_ℝ| ^ r + t * |⟪W1 i, W1 j⟫_ℝ| ^ r := by
    intro i j hi hj h
    rw [← hxA (v i) (v j) h]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx0v i j hi hj h, hx1v i j hi hj h]
  -- vectors on the cycle
  set u : ℕ → EuclideanSpace ℝ V := fun i => u' (v i)
  have hneq : ∀ i j, i ≤ m → j ≤ m → i ≠ j → v i ≠ v j :=
    fun i j hi hj hij h => hij (hinj i j hi hj h)
  have hu_inner : ∀ i j, i ≤ m → j ≤ m → i ≠ j → ⟪u i, u j⟫_ℝ = A (v i) (v j) :=
    fun i j hi hj hij => hu' _ _ (hneq i j hi hj hij)
  have hchain := chain_ineq u (fun i => if i = 0 ∨ i = m then 1 else s2) hm
    (fun i hi => hu'1 _) (fun i j hj hij hnot => by
      rw [hu_inner i j (by omega) hj (by omega)]
      have hnc : ¬ Consec m i j := by
        simp only [Consec]; omega
      refine entry_eq_zero hr0 hA hxA fun h => ?_
      rw [hxA (v i) (v j) h, hcomb i j (by omega) hj h, horth0 i j (by omega) hj (by omega) hnc,
        horth1 i j (by omega) hj (by omega) hnc, abs_zero, Real.zero_rpow hr0.ne']
      ring)
  -- evaluate the chain inequality
  have habs : ∀ i j, i ≤ m → j ≤ m → ∀ h : G.Adj (v i) (v j),
      |A (v i) (v j)| = ((1 - t) * |⟪W0 i, W0 j⟫_ℝ| ^ r + t * |⟪W1 i, W1 j⟫_ℝ| ^ r) ^ (1 / r) := by
    intro i j hi hj h
    rw [← hcomb i j hi hj h, rpow_inv_rpow' hr0 (abs_nonneg _)]
  have hterm : ∀ i ∈ Finset.range m,
      |(if i = 0 ∨ i = m then (1 : ℝ) else s2)| * |(if i + 1 = 0 ∨ i + 1 = m then 1 else s2)| *
        |⟪u i, u (i + 1)⟫_ℝ| =
      if i + 1 = m then s2 * ((1 - t) * (1 / s2) ^ r + t * B ^ r) ^ (1 / r) else 1 := by
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [hu_inner i (i + 1) (by omega) (by omega) (by omega), habs i (i + 1) (by omega) (by omega)
      (hadj i hi)]
    by_cases hlast : i + 1 = m
    · have hi' : i = m - 1 := by omega
      subst hi'
      rw [if_pos hlast, hlast, hlast0, hlast1, if_neg (by omega), if_pos (Or.inr rfl)]
      have e1 : |-(1 / s2)| ^ r = (1 / s2) ^ r := by
        rw [abs_neg, abs_of_pos (one_div_pos.2 hs2pos)]
      have hminv : 0 < 1 / (m : ℝ) := by positivity
      have hneg : β - α < 0 := by rw [hβ, neg_div]; linarith
      have e2 : |(β - α) / s2| = B := by
        rw [hBdef, abs_div, abs_of_pos hs2pos, abs_of_neg hneg, hβ]
        ring
      rw [e1, e2, abs_of_pos hs2pos, abs_one, mul_one]
    · rw [if_neg hlast]
      have hW : ∀ k, k ≤ m - 1 → W1 k = W0 k := fun k hk => hW1_ne k (by omega)
      rw [hW i (by omega), hW (i + 1) (by omega)]
      have hsame : (1 - t) * |⟪W0 i, W0 (i + 1)⟫_ℝ| ^ r + t * |⟪W0 i, W0 (i + 1)⟫_ℝ| ^ r =
          |⟪W0 i, W0 (i + 1)⟫_ℝ| ^ r := by ring
      rw [hsame, rpow_inv_rpow' hr0 (abs_nonneg _)]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [hfirst0, if_pos (Or.inl rfl), if_neg (by omega), abs_one, one_mul,
          abs_of_pos hs2pos, abs_of_pos (one_div_pos.2 hs2pos)]
        rw [one_div, mul_inv_cancel₀ hs2pos.ne']
      · rw [hmid0 i hi0 (by omega), if_neg (by omega), if_neg (by omega), abs_of_pos hs2pos]
        rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linear_combination (1 / 2 : ℝ) * hs2sq
  rw [Finset.sum_congr rfl hterm] at hchain
  -- closing term
  have hcl_abs : |⟪u 0, u m⟫_ℝ| = t ^ (1 / r) * (1 / m) := by
    rw [hu_inner 0 m (by omega) le_rfl (by omega), habs 0 m (by omega) le_rfl hcl, hclose0,
      hclose1, abs_zero, Real.zero_rpow hr0.ne', mul_zero, zero_add, hβ,
      Real.mul_rpow ht0.le (Real.rpow_nonneg (abs_nonneg _) _), rpow_inv_rpow' hr0 (abs_nonneg _)]
    rw [abs_div, abs_neg, abs_one, abs_of_pos hmpos]
  rw [hcl_abs] at hchain
  -- sums
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [Finset.sum_range_succ, if_pos rfl, Finset.sum_ite_of_false (fun i hi h => by
    simp at hi; omega), Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hchain
  have hsq : ∑ i ∈ Finset.range (n + 2 + 1), (if i = 0 ∨ i = n + 2 then (1 : ℝ) else s2) ^ 2 =
      2 * ((n : ℝ) + 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ', if_pos (Or.inr rfl),
      if_pos (Or.inl rfl)]
    have : ∀ i ∈ Finset.range (n + 1),
        (if i + 1 = 0 ∨ i + 1 = n + 2 then (1 : ℝ) else s2) ^ 2 = 2 := by
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [if_neg (by omega), hs2sq]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  rw [hsq, if_pos (Or.inl rfl), if_pos (Or.inr rfl), abs_one, one_mul, one_mul] at hchain
  push_cast at hchain hkey
  -- `√2 a ≤ 1 + c` contradicts the choice of `t`
  have : s2 * (t ^ (1 / r) * (1 / ((n : ℝ) + 2) / s2)) = t ^ (1 / r) * (1 / ((n : ℝ) + 2)) := by
    field_simp
  have h2 := mul_lt_mul_of_pos_left hkey hs2pos
  rw [this, mul_sub, mul_one_div_cancel hs2pos.ne'] at h2
  linarith

/-- **Theorem 4.1, row `0 < r < 1`.** `Q_r(G)` is convex iff `G` is a forest. -/
theorem convex_powerImage_iff_isAcyclic (G : SimpleGraph V) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Convex ℝ (powerImage G r) ↔ G.IsAcyclic := by
  refine ⟨fun hconv => ?_, fun h => convex_powerImage_of_isAcyclic G h hr0 hr1.le⟩
  by_contra hcyc
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hcyc
  obtain ⟨u, c, hc⟩ := hcyc
  have h3 := hc.three_le_length
  have hinj := hc.getVert_injOn'
  refine not_convex_powerImage_of_cycle G hr0 hr1 (v := c.getVert) (m := c.length - 1)
    (by omega) (fun i j hi hj h => hinj (by simpa using hi) (by simpa using hj) h)
    (fun k hk => c.adj_getVert_succ (by omega)) ?_ hconv
  have := c.adj_getVert_succ (i := c.length - 1) (by omega)
  rw [show c.length - 1 + 1 = c.length by omega, c.getVert_length] at this
  rw [c.getVert_zero]
  exact this.symm

end PSDPowered
