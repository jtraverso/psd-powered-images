/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.ThetaChain

/-!
# The theta relation (Paper III, §4.3)

If the branch vertex `a` of a theta subgraph is *tight* (the Schur complement of `a` against the
three internal paths vanishes), its Gram vector is the combination `∑ αᵢ fᵢ` of the dual vectors
of the paths, and the inner product with the other branch vertex is forced:

  `⟪w_a, w_b⟫ = ∑ᵢ αᵢ βᵢ qᵢ`,  `qᵢ = 2 / (kᵢ + 1)`

(`PSDPowered.theta_relation`, abstract form; `PSDPowered.theta_feasible_relation`, for a feasible
correction with magnitude `1/2` on the internal path edges and zero on every other pair outside
the theta).
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

section Abstract

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A vector seeing only the first chain vector pairs with the first dual vector. -/
theorem inner_dualA_of_first {u : ℕ → F} {k : ℕ} {w : F} {α : ℝ}
    (hw : ∀ s, s < k → ⟪w, u s⟫_ℝ = if s = 0 then α else 0) :
    ⟪w, ∑ t ∈ Finset.range k, dA k t • u t⟫_ℝ = α * (2 * k / (k + 1)) := by
  rw [inner_sum]
  simp only [real_inner_smul_right]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [Finset.sum_eq_single 0]
  · rw [hw 0 hk, if_pos rfl]; unfold dA; push_cast; ring
  · intro t ht h0; rw [hw t (Finset.mem_range.1 ht), if_neg h0, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hk) h

/-- A vector seeing only the last chain vector pairs with the first dual vector through the
corner `q = 2/(k+1)`. -/
theorem inner_dualA_of_last {u : ℕ → F} {k : ℕ} {w : F} {β : ℝ}
    (hw : ∀ s, s < k → ⟪w, u s⟫_ℝ = if s + 1 = k then β else 0) :
    ⟪w, ∑ t ∈ Finset.range k, dA k t • u t⟫_ℝ = if k = 0 then 0 else β * (2 / (k + 1)) := by
  rw [inner_sum]
  simp only [real_inner_smul_right]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [if_neg hk.ne', Finset.sum_eq_single (k - 1)]
  · rw [hw (k - 1) (by omega), if_pos (show k - 1 + 1 = k by omega)]
    unfold dA; rw [Nat.cast_sub (show 1 ≤ k by omega)]; push_cast; ring
  · intro t ht h0
    rw [hw t (Finset.mem_range.1 ht), if_neg (show ¬ (t + 1 = k) by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- Combinations of mutually orthogonal families are orthogonal. -/
theorem inner_sums_orth {u v : ℕ → F} {k l : ℕ} (c d : ℕ → ℝ)
    (h : ∀ s t, s < k → t < l → ⟪u s, v t⟫_ℝ = 0) :
    ⟪∑ s ∈ Finset.range k, c s • u s, ∑ t ∈ Finset.range l, d t • v t⟫_ℝ = 0 := by
  rw [sum_inner]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [real_inner_smul_left, real_inner_smul_right,
    h s t (Finset.mem_range.1 hs) (Finset.mem_range.1 ht)]
  ring

/-- **The theta relation** (abstract form). -/
theorem theta_relation (u : Fin 3 → ℕ → F) (k : Fin 3 → ℕ) (hu : ∀ i, IsChain (u i) (k i))
    (hcross : ∀ i j, i ≠ j → ∀ s t, s < k i → t < k j → ⟪u i s, u j t⟫_ℝ = 0)
    {wa wb : F} (ha1 : ⟪wa, wa⟫_ℝ = 1) (α β : Fin 3 → ℝ)
    (ha : ∀ i s, s < k i → ⟪wa, u i s⟫_ℝ = if s = 0 then α i else 0)
    (hb : ∀ i s, s < k i → ⟪wb, u i s⟫_ℝ = if s + 1 = k i then β i else 0)
    (htight : ∑ i, α i ^ 2 * (2 * k i / (k i + 1)) = 1) :
    ⟪wa, wb⟫_ℝ = ∑ i, (if k i = 0 then 0 else α i * β i * (2 / (k i + 1))) := by
  set f : Fin 3 → F := fun i => ∑ t ∈ Finset.range (k i), dA (k i) t • u i t with hf
  have hwf : ∀ i, ⟪wa, f i⟫_ℝ = α i * (2 * k i / (k i + 1)) := fun i =>
    inner_dualA_of_first (ha i)
  have hff : ∀ i j, ⟪f i, f j⟫_ℝ = if i = j then 2 * (k i : ℝ) / (k i + 1) else 0 := by
    intro i j
    split_ifs with h
    · subst h
      rcases Nat.eq_zero_or_pos (k i) with h0 | h0
      · simp [hf, h0]
      · exact dualA_self (hu i) h0
    · exact inner_sums_orth _ _ (fun s t hs ht => hcross i j h s t hs ht)
  have hbf : ∀ i, ⟪wb, f i⟫_ℝ = if k i = 0 then 0 else β i * (2 / (k i + 1)) := fun i =>
    inner_dualA_of_last (hb i)
  set Fv : F := ∑ i, α i • f i with hFv
  have h1 : ⟪wa, Fv⟫_ℝ = ∑ i, α i ^ 2 * (2 * k i / (k i + 1)) := by
    rw [hFv, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, hwf]; ring
  have h2 : ⟪Fv, Fv⟫_ℝ = ∑ i, α i ^ 2 * (2 * k i / (k i + 1)) := by
    rw [hFv, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, hff, if_pos rfl]; ring
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, hff, if_neg (Ne.symm hji)]; ring
    · simp
  have hz : ⟪wa - Fv, wa - Fv⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm wa Fv, h1, h2, ha1,
      htight]
    ring
  have hwa : wa = Fv := sub_eq_zero.1 (inner_self_eq_zero.1 hz)
  rw [hwa, real_inner_comm wb Fv, hFv, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, hbf]
  split_ifs <;> ring

end Abstract

/-! ## The relation for a feasible correction -/

theorem abs_signSeq (c : ℕ → ℝ) (t : ℕ) : |signSeq c t| = 1 :=
  (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs, signSeq_sq])

/-- **The theta relation for a feasible correction.** Magnitude `1/2` on the internal path edges,
zero on every pair which is not a theta pair, and `a` tight force
`A_ab = ∑ᵢ αᵢ βᵢ · 2/(kᵢ+1)` with `|αᵢ| = |A_{a,pᵢ₁}|`, `|βᵢ| = |A_{pᵢₖ,b}|`. -/
theorem theta_feasible_relation {G : SimpleGraph V} (T : Theta G) {A : Matrix V V ℝ}
    (hA : Feasible G A)
    (H1 : ∀ i t, 1 ≤ t → t < T.k i → |A (T.p i t) (T.p i (t + 1))| = 1 / 2)
    (H2 : ∀ v w, ¬ T.Pair v w → A v w = 0)
    (H3 : ∑ i, (if T.k i = 0 then 0 else A T.a (T.p i 1) ^ 2) * (2 * T.k i / (T.k i + 1)) = 1) :
    ∃ α β : Fin 3 → ℝ, (∀ i, T.k i ≠ 0 → |α i| = |A T.a (T.p i 1)|) ∧
      (∀ i, |β i| = |A (T.p i (T.k i)) T.b|) ∧
      A T.a T.b = ∑ i, (if T.k i = 0 then 0 else α i * β i * (2 / (T.k i + 1))) := by
  obtain ⟨w, hw1, hwA⟩ := exists_unit_gram hA
  have hsym : ∀ x y, A x y = A y x := symm_of_isHermitian hA.1
  let c : Fin 3 → ℕ → ℝ := fun i t => ⟪w (T.p i (t + 1)), w (T.p i (t + 2))⟫_ℝ
  let u : Fin 3 → ℕ → EuclideanSpace ℝ V := fun i t => signSeq (c i) t • w (T.p i (t + 1))
  let α : Fin 3 → ℝ := fun i => if T.k i = 0 then 0 else signSeq (c i) 0 * A T.a (T.p i 1)
  let β : Fin 3 → ℝ := fun i => signSeq (c i) (T.k i - 1) * A (T.p i (T.k i)) T.b
  -- distinct internal vertices
  have hne : ∀ i j s t, 1 ≤ s → s ≤ T.k i → 1 ≤ t → t ≤ T.k j → ¬ (i = j ∧ s = t) →
      T.p i s ≠ T.p j t := fun i j s t hs hsk ht htk hn h => hn (T.hinj i j s t hs hsk ht htk h)
  have hu : ∀ i, IsChain (u i) (T.k i) := by
    intro i
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s t ht hst => ?_⟩
    · simp only [u, real_inner_smul_left, real_inner_smul_right, hw1]
      have := signSeq_sq (c i) s
      linear_combination this
    · simp only [u, real_inner_smul_left, real_inner_smul_right]
      have h := signSeq_succ (c i) s
      have hc : |c i s| = 1 / 2 := by
        simp only [c]
        rw [hwA _ _ (hne i i (s + 1) (s + 2) (by omega) (by omega) (by omega) (by omega)
          (fun h => absurd h.2 (by omega)))]
        exact H1 i (s + 1) (by omega) (by omega)
      have e : ⟪w (T.p i (s + 1)), w (T.p i (s + 1 + 1))⟫_ℝ = c i s := rfl
      rw [e]
      rw [hc] at h
      linear_combination h
    · simp only [u, real_inner_smul_left, real_inner_smul_right]
      rw [hwA _ _ (hne i i (s + 1) (t + 1) (by omega) (by omega) (by omega) (by omega)
        (fun h => absurd h.2 (by omega))), H2 _ _ (T.not_pair_int (by omega) (by omega)
          (by omega) (by omega) (fun h => by rcases h.2 with h' | h' <;> omega))]
      ring
  have hcross : ∀ i j, i ≠ j → ∀ s t, s < T.k i → t < T.k j → ⟪u i s, u j t⟫_ℝ = 0 := by
    intro i j hij s t hs ht
    simp only [u, real_inner_smul_left, real_inner_smul_right]
    rw [hwA _ _ (hne i j (s + 1) (t + 1) (by omega) (by omega) (by omega) (by omega)
      (fun h => hij h.1)), H2 _ _ (T.not_pair_int (by omega) (by omega) (by omega) (by omega)
        (fun h => hij h.1))]
    ring
  have ha : ∀ i s, s < T.k i → ⟪w T.a, u i s⟫_ℝ = if s = 0 then α i else 0 := by
    intro i s hs
    simp only [u, real_inner_smul_right]
    rw [hwA _ _ (T.hpa i (s + 1) (by omega) (by omega)).symm]
    split_ifs with h0
    · subst h0
      simp only [α, if_neg (show T.k i ≠ 0 by omega), zero_add]
      try ring
    · rw [H2 _ _ (T.not_pair_a_int (by omega) (by omega))]; ring
  have hb : ∀ i s, s < T.k i → ⟪w T.b, u i s⟫_ℝ = if s + 1 = T.k i then β i else 0 := by
    intro i s hs
    simp only [u, real_inner_smul_right]
    rw [hwA _ _ (T.hpb i (s + 1) (by omega) (by omega)).symm]
    split_ifs with h0
    · simp only [β]
      rw [show T.k i - 1 = s by omega, ← h0, hsym]
    · rw [H2 _ _ (T.not_pair_b_int (by omega) (by omega))]; ring
  have htight : ∑ i, α i ^ 2 * (2 * T.k i / (T.k i + 1)) = 1 := by
    refine (Finset.sum_congr rfl fun i _ => ?_).trans H3
    simp only [α]
    split_ifs
    · ring
    · rw [mul_pow, signSeq_sq, one_mul]
  have hrel := theta_relation u T.k hu hcross (hw1 T.a) α β ha hb htight
  refine ⟨α, β, fun i hi => ?_, fun i => ?_, ?_⟩
  · simp only [α, if_neg hi, abs_mul, abs_signSeq, one_mul]
  · simp only [β, abs_mul, abs_signSeq, one_mul]
  · rw [← hwA _ _ T.hab, hrel]

end PSDPowered
