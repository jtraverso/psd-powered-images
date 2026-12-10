/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.ThetaRealize

/-!
# A theta subgraph obstructs convexity of `Q₁` (Paper III, Theorem 4.1, row `r = 1`, necessity)

With `a` tight (`∑ αᵢ² hᵢ = 1`, `αᵢ` fixed) the theta relation forces the three "path values"
`σᵢ = αᵢ βᵢ qᵢ` (or `-A_ab` for a direct edge) to sum to zero. Their magnitudes are coordinates
of `Q₁`: the points with magnitudes `(2, 1, 1)δ` and `(1, 2, 1)δ` are realizable
(`PSDPowered.Theta.point`), their midpoint `(3/2, 3/2, 1)δ` is not, since no choice of signs makes
`±3/2 ± 3/2 ± 1` vanish. Hence `Q₁(G)` is not convex as soon as `G` contains a theta subgraph
(`PSDPowered.Theta.not_convex_powerImage_one`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Theta

variable {G : SimpleGraph V} (T : Theta G)

/-- `hᵢ = 2kᵢ/(kᵢ+1)`. -/
def hh (i : Fin 3) : ℝ := 2 * T.k i / (T.k i + 1)

/-- `qᵢ = 2/(kᵢ+1)`. -/
def qq (i : Fin 3) : ℝ := 2 / (T.k i + 1)

/-- Number of paths with an internal vertex. -/
def NN : ℝ := ∑ i, (if T.k i = 0 then 0 else 1 : ℝ)

/-- The fixed magnitudes at `a`: `aᵢ² hᵢ = 1/N`. -/
def aa (i : Fin 3) : ℝ := if T.k i = 0 then 0 else Real.sqrt (1 / (T.NN * T.hh i))

theorem exists_nonzero : ∃ i, T.k i ≠ 0 := by
  by_contra h
  push Not at h
  exact absurd (T.hdir 0 1 (h 0) (h 1)) (by decide)

theorem others_nonzero {j : Fin 3} (hj : T.k j = 0) {i : Fin 3} (hij : i ≠ j) : T.k i ≠ 0 :=
  fun hi => hij (T.hdir i j hi hj)

theorem NN_pos : 0 < T.NN := by
  obtain ⟨i, hi⟩ := T.exists_nonzero
  have : (if T.k i = 0 then 0 else 1 : ℝ) ≤ T.NN :=
    Finset.single_le_sum (f := fun i => (if T.k i = 0 then 0 else 1 : ℝ))
      (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
  rw [if_neg hi] at this
  linarith

theorem hh_pos {i : Fin 3} (hi : T.k i ≠ 0) : 0 < T.hh i := by
  unfold hh
  have : (0 : ℝ) < T.k i := by exact_mod_cast Nat.pos_of_ne_zero hi
  positivity

theorem qq_pos (i : Fin 3) : 0 < T.qq i := by unfold qq; positivity

theorem aa_pos {i : Fin 3} (hi : T.k i ≠ 0) : 0 < T.aa i := by
  unfold aa
  rw [if_neg hi]
  have := T.NN_pos
  have := T.hh_pos hi
  exact Real.sqrt_pos.2 (by positivity)

theorem aa_sq {i : Fin 3} (hi : T.k i ≠ 0) : T.aa i ^ 2 * T.hh i = 1 / T.NN := by
  have := T.NN_pos
  have := T.hh_pos hi
  unfold aa
  rw [if_neg hi, Real.sq_sqrt (by positivity)]
  field_simp

theorem tight : ∑ i, T.aa i ^ 2 * (2 * T.k i / (T.k i + 1)) = 1 := by
  have e : ∀ i, T.aa i ^ 2 * (2 * T.k i / (T.k i + 1)) =
      (if T.k i = 0 then 0 else 1 : ℝ) / T.NN := by
    intro i
    by_cases hi : T.k i = 0
    · simp [aa, hi]
    · rw [if_neg hi, ← T.aa_sq hi]; rfl
  simp only [e]
  rw [← Finset.sum_div]
  exact div_self T.NN_pos.ne'

/-- The constant bounding the norm at `b`. -/
def KK : ℝ := ∑ i, (if T.k i = 0 then 0 else 4 * T.hh i / (T.aa i * T.qq i) ^ 2)

theorem KK_nonneg : 0 ≤ T.KK :=
  Finset.sum_nonneg fun i _ => by
    split_ifs with hi
    · exact le_rfl
    · have := T.hh_pos hi; positivity

theorem pair_ab (h : T.Pair T.a T.b) : ∃ i, T.k i = 0 := by
  rcases h with ⟨i, t, h1, h2, ⟨e1, -⟩ | ⟨-, e1⟩⟩ | ⟨i, h1, ⟨-, e1⟩ | ⟨e1, -⟩⟩ |
    ⟨i, h1, ⟨e1, -⟩ | ⟨-, e1⟩⟩ | ⟨hd, -⟩
  · exact absurd e1.symm (T.hpa i t h1 h2.le)
  · exact absurd e1.symm (T.hpa i (t + 1) (by omega) h2)
  · exact absurd e1.symm (T.hpb i 1 le_rfl h1)
  · first | exact absurd e1 T.hab | exact absurd e1 T.hab.symm
  · exact absurd e1.symm (T.hpa i _ h1 le_rfl)
  · first | exact absurd e1 T.hab | exact absurd e1 T.hab.symm
  · exact hd

/-- **A realizable point** with path values `τ` (`∑ τᵢ = 0`, `|τᵢ| ≤ 2δ`). -/
theorem point {δ : ℝ} (hδK : δ ^ 2 * T.KK ≤ 1) (τ : Fin 3 → ℝ) (hτ : ∑ i, τ i = 0)
    (hτb : ∀ i, τ i ^ 2 ≤ 4 * δ ^ 2) :
    ∃ A : Matrix V V ℝ, Feasible G A ∧
      (∀ i t, 1 ≤ t → t < T.k i → |A (T.p i t) (T.p i (t + 1))| = 1 / 2) ∧
      (∀ i, T.k i ≠ 0 → |A T.a (T.p i 1)| = T.aa i) ∧
      (∀ i, T.k i ≠ 0 → T.aa i * |A (T.p i (T.k i)) T.b| * T.qq i = |τ i|) ∧
      (∀ i, T.k i = 0 → |A T.a T.b| = |τ i|) ∧ (∀ v w, ¬ T.Pair v w → A v w = 0) := by
  set β : Fin 3 → ℝ := fun i => if T.k i = 0 then 0 else τ i / (T.aa i * T.qq i) with hβdef
  have hb : ∀ i, β i ^ 2 * (2 * T.k i / (T.k i + 1)) ≤
      δ ^ 2 * (if T.k i = 0 then 0 else 4 * T.hh i / (T.aa i * T.qq i) ^ 2) := by
    intro i
    by_cases hi : T.k i = 0
    · simp [β, hi]
    · simp only [β, if_neg hi]
      have hq : 0 < T.aa i * T.qq i := mul_pos (T.aa_pos hi) (T.qq_pos i)
      have hh := T.hh_pos hi
      have e1 : (τ i / (T.aa i * T.qq i)) ^ 2 * (2 * T.k i / (T.k i + 1)) =
          τ i ^ 2 * (T.hh i / (T.aa i * T.qq i) ^ 2) := by
        unfold Theta.hh; ring
      have e2 : δ ^ 2 * (4 * T.hh i / (T.aa i * T.qq i) ^ 2) =
          (4 * δ ^ 2) * (T.hh i / (T.aa i * T.qq i) ^ 2) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (hτb i) (by positivity)
  have hsum : ∑ i, β i ^ 2 * (2 * T.k i / (T.k i + 1)) ≤ 1 := by
    calc _ ≤ ∑ i, δ ^ 2 * (if T.k i = 0 then 0 else 4 * T.hh i / (T.aa i * T.qq i) ^ 2) :=
          Finset.sum_le_sum fun i _ => hb i
      _ = δ ^ 2 * T.KK := by rw [← Finset.mul_sum]; rfl
      _ ≤ 1 := hδK
  set ρ := Real.sqrt (1 - ∑ i, β i ^ 2 * (2 * T.k i / (T.k i + 1)))
  have hρ : ∑ i, β i ^ 2 * (2 * T.k i / (T.k i + 1)) + ρ ^ 2 = 1 := by
    rw [Real.sq_sqrt (sub_nonneg.2 hsum)]; ring
  have hterm : ∀ i, T.k i ≠ 0 → T.aa i * (τ i / (T.aa i * T.qq i)) * T.qq i = τ i := by
    intro i hi
    have h1 := (T.aa_pos hi).ne'
    have h2 := (T.qq_pos i).ne'
    field_simp
  have hf : forced T.k T.aa β = ∑ i, (if T.k i = 0 then 0 else τ i) := by
    unfold forced
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : T.k i = 0
    · simp [hi]
    · simp only [β, if_neg hi]
      exact hterm i hi
  have hforced : (∀ i, T.k i ≠ 0) → forced T.k T.aa β = 0 := by
    intro h
    rw [hf, Finset.sum_congr rfl fun i _ => if_neg (h i)]
    exact hτ
  obtain ⟨A, hA, P1, P2, P3, P4, P5⟩ := T.realize T.tight hρ hforced
  refine ⟨A, hA, P1, fun i hi => ?_, fun i hi => ?_, fun j hj => ?_, P5⟩
  · rw [P2 i (Nat.pos_of_ne_zero hi), abs_of_pos (T.aa_pos hi)]
  · rw [P3 i (Nat.pos_of_ne_zero hi)]
    simp only [β, if_neg hi]
    have hq : 0 < T.aa i * T.qq i := mul_pos (T.aa_pos hi) (T.qq_pos i)
    have h1 := (T.aa_pos hi).ne'
    have h2 := (T.qq_pos i).ne'
    rw [abs_div, abs_of_pos hq]
    field_simp
  · rw [P4, hf]
    have hsplit : ∑ i, τ i = ∑ i, (if T.k i = 0 then 0 else τ i) +
        ∑ i, (if T.k i = 0 then τ i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have hone : ∑ i, (if T.k i = 0 then τ i else 0) = τ j := by
      rw [Finset.sum_eq_single j]
      · rw [if_pos hj]
      · intro i _ hij; rw [if_neg (T.others_nonzero hj hij)]
      · simp
    rw [hone, hτ] at hsplit
    rw [show ∑ i, (if T.k i = 0 then 0 else τ i) = -τ j by linarith, abs_neg]

include T in
/-- **Theorem 4.1, row `r = 1`, necessity.** A theta subgraph makes `Q₁(G)` non-convex. -/
theorem not_convex_powerImage_one : ¬ Convex ℝ (powerImage G 1) := by
  intro hconv
  have hK := T.KK_nonneg
  set δ : ℝ := 1 / (T.KK + 1) with hδdef
  have hδ : 0 < δ := by positivity
  have hδK : δ ^ 2 * T.KK ≤ 1 := by
    rw [hδdef, div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    nlinarith
  set τ1 : Fin 3 → ℝ := ![2 * δ, -δ, -δ]
  set τ2 : Fin 3 → ℝ := ![-δ, 2 * δ, -δ]
  have hb1 : ∀ i, τ1 i ^ 2 ≤ 4 * δ ^ 2 := by
    intro i; fin_cases i <;> simp [τ1] <;> nlinarith
  have hb2 : ∀ i, τ2 i ^ 2 ≤ 4 * δ ^ 2 := by
    intro i; fin_cases i <;> simp [τ2] <;> nlinarith
  obtain ⟨A1, hA1, I1, a1, b1, c1, z1⟩ :=
    T.point hδK τ1 (by simp [τ1, Fin.sum_univ_three]; ring) hb1
  obtain ⟨A2, hA2, I2, a2, b2, c2, z2⟩ :=
    T.point hδK τ2 (by simp [τ2, Fin.sum_univ_three]; ring) hb2
  have hs1 := symm_of_isHermitian hA1.1
  have hs2 := symm_of_isHermitian hA2.1
  have hx1 : powVec G 1 A1 ∈ powerImage G 1 :=
    ⟨A1, hA1, fun i j h => powVec_apply G 1 hs1 i j h⟩
  have hx2 : powVec G 1 A2 ∈ powerImage G 1 :=
    ⟨A2, hA2, fun i j h => powVec_apply G 1 hs2 i j h⟩
  obtain ⟨A, hA, hx⟩ := hconv hx1 hx2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcoord : ∀ i j, G.Adj i j → |A i j| = (|A1 i j| + |A2 i j|) / 2 := by
    intro i j h
    have := hx i j h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, powVec_apply G 1 hs1 i j h,
      powVec_apply G 1 hs2 i j h, Real.rpow_one] at this
    linarith
  have H1 : ∀ i t, 1 ≤ t → t < T.k i → |A (T.p i t) (T.p i (t + 1))| = 1 / 2 := by
    intro i t ht htk
    rw [hcoord _ _ (T.adj_p i t ht htk), I1 i t ht htk, I2 i t ht htk]; norm_num
  have H2 : ∀ v w, ¬ T.Pair v w → A v w = 0 := by
    intro v w hn
    by_cases h : G.Adj v w
    · have := hcoord v w h
      rw [z1 v w hn, z2 v w hn, abs_zero, add_zero, zero_div] at this
      exact abs_eq_zero.1 this
    · exact hA.2.2 v w h
  have Ha : ∀ i, T.k i ≠ 0 → |A T.a (T.p i 1)| = T.aa i := by
    intro i hi
    rw [hcoord _ _ (T.adj_a i (Nat.pos_of_ne_zero hi)), a1 i hi, a2 i hi]; ring
  have H3 : ∑ i, (if T.k i = 0 then 0 else A T.a (T.p i 1) ^ 2) *
      (2 * T.k i / (T.k i + 1)) = 1 := by
    refine (Finset.sum_congr rfl fun i _ => ?_).trans T.tight
    by_cases hi : T.k i = 0
    · simp [aa, hi]
    · rw [if_neg hi, ← sq_abs, Ha i hi]
  obtain ⟨α, β, hα, hβ, hrel⟩ := theta_feasible_relation T hA H1 H2 H3
  -- the path values
  set σ : Fin 3 → ℝ := fun i =>
    if T.k i = 0 then -A T.a T.b else α i * β i * (2 / (T.k i + 1)) with hσdef
  have hσsum : ∑ i, σ i = 0 := by
    by_cases hd : ∃ j, T.k j = 0
    · obtain ⟨j, hj⟩ := hd
      have hsplit : ∑ i, σ i = ∑ i, (if T.k i = 0 then -A T.a T.b else 0) +
          ∑ i, (if T.k i = 0 then 0 else α i * β i * (2 / (T.k i + 1))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [σ]
        split_ifs <;> ring
      have hone : ∑ i, (if T.k i = 0 then -A T.a T.b else 0) = -A T.a T.b := by
        rw [Finset.sum_eq_single j]
        · rw [if_pos hj]
        · intro i _ hij; rw [if_neg (T.others_nonzero hj hij)]
        · simp
      rw [hsplit, hone, ← hrel]; ring
    · push Not at hd
      have hab : A T.a T.b = 0 := H2 _ _ fun h => by
        obtain ⟨j, hj⟩ := T.pair_ab h
        exact hd j hj
      rw [← hab, hrel]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [σ, if_neg (hd i)]
  have hσabs : ∀ i, |σ i| = (|τ1 i| + |τ2 i|) / 2 := by
    intro i
    by_cases hi : T.k i = 0
    · simp only [σ, if_pos hi, abs_neg]
      rw [hcoord _ _ (T.adj_ab ⟨i, hi⟩), c1 i hi, c2 i hi]
    · simp only [σ, if_neg hi]
      rw [abs_mul, abs_mul, hα i hi, Ha i hi, hβ i,
        hcoord _ _ (T.adj_b i (Nat.pos_of_ne_zero hi)), ← b1 i hi, ← b2 i hi,
        abs_of_pos (show (0 : ℝ) < 2 / (T.k i + 1) by positivity)]
      unfold qq
      ring
  have e0 := hσabs 0
  have e1 := hσabs 1
  have e2 := hσabs 2
  have t10 : τ1 0 = 2 * δ := by first | rfl | simp [τ1]
  have t11 : τ1 1 = -δ := by first | rfl | simp [τ1]
  have t12 : τ1 2 = -δ := by first | rfl | simp [τ1]
  have t20 : τ2 0 = -δ := by first | rfl | simp [τ2]
  have t21 : τ2 1 = 2 * δ := by first | rfl | simp [τ2]
  have t22 : τ2 2 = -δ := by first | rfl | simp [τ2]
  have h2δ : (0 : ℝ) < 2 * δ := by positivity
  rw [t10, t20] at e0
  rw [t11, t21] at e1
  rw [t12, t22] at e2
  simp only [abs_neg, abs_of_pos hδ, abs_of_pos h2δ] at e0 e1 e2
  rw [Fin.sum_univ_three] at hσsum
  rcases abs_eq (by positivity : (0 : ℝ) ≤ (2 * δ + δ) / 2) |>.1 e0 with h0 | h0 <;>
    rcases abs_eq (by positivity : (0 : ℝ) ≤ (δ + 2 * δ) / 2) |>.1 e1 with h1 | h1 <;>
    rcases abs_eq (by positivity : (0 : ℝ) ≤ (δ + δ) / 2) |>.1 e2 with h2 | h2 <;>
    linarith

end Theta

end PSDPowered
