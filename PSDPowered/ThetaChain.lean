/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.Cactus
public import PSDPowered.GramTools

/-!
# Theta subgraphs and dual vectors of a path (Paper III, §4.3)

* `PSDPowered.Theta G`: a theta subgraph of `G`: vertices `a ≠ b` and three internally disjoint
  `a`–`b` paths `a, p i 1, …, p i (k i), b` (`i : Fin 3`), at most one of them direct
  (`k i = 0`, the edge `ab`). Edges of `G` among these vertices other than the path edges are
  allowed (they are set to zero by the obstruction, Lemma 2.1).
* `PSDPowered.IsChain u k`: unit vectors `u 0, …, u (k-1)` with consecutive inner products `-1/2`
  and the other pairs orthogonal (the Gram matrix `D` of an internal path, after switching).
* `PSDPowered.inner_dualA`, `PSDPowered.inner_dualB`: the explicit dual vectors
  `f = ∑ dA_t u_t`, `g = ∑ dB_t u_t` (`dA_t = 2(k - t)/(k + 1)`, `dB_t = 2(t + 1)/(k + 1)`)
  satisfy `⟪u_s, f⟫ = [s = 0]`, `⟪u_s, g⟫ = [s = k - 1]`. Hence `‖f‖² = ‖g‖² = 2k/(k+1)`
  (the inverse corners `h_i = j_i` of the paper) and `⟪f, g⟫ = 2/(k+1)` (the corner `q_i`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Theta subgraphs -/

/-- A theta subgraph: three internally disjoint `a`–`b` paths, at most one of length one. -/
structure Theta (G : SimpleGraph V) where
  /-- First branch vertex. -/
  a : V
  /-- Second branch vertex. -/
  b : V
  /-- Number of internal vertices of each path. -/
  k : Fin 3 → ℕ
  /-- Internal vertices `p i 1, …, p i (k i)`. -/
  p : Fin 3 → ℕ → V
  hab : a ≠ b
  hdir : ∀ i j, k i = 0 → k j = 0 → i = j
  hinj : ∀ i j t s, 1 ≤ t → t ≤ k i → 1 ≤ s → s ≤ k j → p i t = p j s → i = j ∧ t = s
  hpa : ∀ i t, 1 ≤ t → t ≤ k i → p i t ≠ a
  hpb : ∀ i t, 1 ≤ t → t ≤ k i → p i t ≠ b
  adj_a : ∀ i, 1 ≤ k i → G.Adj a (p i 1)
  adj_p : ∀ i t, 1 ≤ t → t < k i → G.Adj (p i t) (p i (t + 1))
  adj_b : ∀ i, 1 ≤ k i → G.Adj (p i (k i)) b
  adj_ab : (∃ i, k i = 0) → G.Adj a b

namespace Theta

variable {G : SimpleGraph V} (T : Theta G)

/-- `v` is an internal vertex. -/
def Int (v : V) : Prop := ∃ q : Fin 3 × ℕ, 1 ≤ q.2 ∧ q.2 ≤ T.k q.1 ∧ T.p q.1 q.2 = v

/-- The pairs carrying the obstruction: path edges and the pair `ab`. -/
def Pair (v w : V) : Prop :=
  (∃ i t, 1 ≤ t ∧ t < T.k i ∧
      ((v = T.p i t ∧ w = T.p i (t + 1)) ∨ (w = T.p i t ∧ v = T.p i (t + 1)))) ∨
    (∃ i, 1 ≤ T.k i ∧ ((v = T.a ∧ w = T.p i 1) ∨ (w = T.a ∧ v = T.p i 1))) ∨
    (∃ i, 1 ≤ T.k i ∧ ((v = T.p i (T.k i) ∧ w = T.b) ∨ (w = T.p i (T.k i) ∧ v = T.b))) ∨
    ((∃ i, T.k i = 0) ∧ ((v = T.a ∧ w = T.b) ∨ (v = T.b ∧ w = T.a)))

theorem pair_symm {v w : V} (h : T.Pair v w) : T.Pair w v := by
  unfold Pair at *
  rcases h with ⟨i, t, h1, h2, h | h⟩ | ⟨i, h1, h | h⟩ | ⟨i, h1, h | h⟩ | ⟨hd, h | h⟩
  · exact Or.inl ⟨i, t, h1, h2, Or.inr h⟩
  · exact Or.inl ⟨i, t, h1, h2, Or.inl h⟩
  · exact Or.inr (Or.inl ⟨i, h1, Or.inr h⟩)
  · exact Or.inr (Or.inl ⟨i, h1, Or.inl h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, h1, Or.inr h⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨i, h1, Or.inl h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hd, Or.inr ⟨h.2, h.1⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hd, Or.inl ⟨h.2, h.1⟩⟩))

/-- Two internal vertices of the same path are a pair only when consecutive. -/
theorem not_pair_int {i j : Fin 3} {t s : ℕ} (ht : 1 ≤ t) (htk : t ≤ T.k i) (hs : 1 ≤ s)
    (hsk : s ≤ T.k j) (h : ¬ (i = j ∧ (s = t + 1 ∨ t = s + 1))) :
    ¬ T.Pair (T.p i t) (T.p j s) := by
  rintro (⟨l, u, h1, h2, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ | ⟨l, h1, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ |
    ⟨l, h1, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ | ⟨-, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩)
  · obtain ⟨rfl, rfl⟩ := T.hinj _ _ _ _ ht htk h1 h2.le e1
    obtain ⟨rfl, rfl⟩ := T.hinj _ _ _ _ hs hsk (by omega) h2 e2
    exact h ⟨rfl, Or.inl rfl⟩
  · obtain ⟨rfl, rfl⟩ := T.hinj _ _ _ _ hs hsk h1 h2.le e1
    obtain ⟨rfl, rfl⟩ := T.hinj _ _ _ _ ht htk (by omega) h2 e2
    exact h ⟨rfl, Or.inr rfl⟩
  all_goals first
    | exact absurd e1 T.hab | exact absurd e1.symm T.hab
    | exact absurd e2 T.hab | exact absurd e2.symm T.hab
    | exact T.hpa _ _ (by omega) (by omega) e1 | exact T.hpa _ _ (by omega) (by omega) e1.symm
    | exact T.hpa _ _ (by omega) (by omega) e2 | exact T.hpa _ _ (by omega) (by omega) e2.symm
    | exact T.hpb _ _ (by omega) (by omega) e1 | exact T.hpb _ _ (by omega) (by omega) e1.symm
    | exact T.hpb _ _ (by omega) (by omega) e2 | exact T.hpb _ _ (by omega) (by omega) e2.symm
    | (obtain ⟨rfl, h'⟩ := T.hinj _ _ _ _ (by omega) (by omega) (by omega) (by omega) e1; omega)
    | (obtain ⟨rfl, h'⟩ := T.hinj _ _ _ _ (by omega) (by omega) (by omega) (by omega) e1.symm
       omega)
    | (obtain ⟨rfl, h'⟩ := T.hinj _ _ _ _ (by omega) (by omega) (by omega) (by omega) e2; omega)
    | (obtain ⟨rfl, h'⟩ := T.hinj _ _ _ _ (by omega) (by omega) (by omega) (by omega) e2.symm
       omega)

/-- `a` and an internal vertex form a pair only for the first vertex of a path. -/
theorem not_pair_a_int {i : Fin 3} {t : ℕ} (ht : 2 ≤ t) (htk : t ≤ T.k i) :
    ¬ T.Pair T.a (T.p i t) := by
  rintro (⟨l, u, h1, h2, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ | ⟨l, h1, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ |
    ⟨l, h1, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ | ⟨-, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩)
  all_goals first
    | exact absurd e1 T.hab | exact absurd e1.symm T.hab
    | exact absurd e2 T.hab | exact absurd e2.symm T.hab
    | exact T.hpa _ _ (by omega) (by omega) e1 | exact T.hpa _ _ (by omega) (by omega) e1.symm
    | exact T.hpa _ _ (by omega) (by omega) e2 | exact T.hpa _ _ (by omega) (by omega) e2.symm
    | exact T.hpb _ _ (by omega) (by omega) e1 | exact T.hpb _ _ (by omega) (by omega) e1.symm
    | exact T.hpb _ _ (by omega) (by omega) e2 | exact T.hpb _ _ (by omega) (by omega) e2.symm
    | (obtain ⟨rfl, h'⟩ := T.hinj _ _ _ _ (by omega) (by omega) (by omega) (by omega) e1; omega)
    | (obtain ⟨rfl, h'⟩ := T.hinj _ _ _ _ (by omega) (by omega) (by omega) (by omega) e1.symm
       omega)
    | (obtain ⟨rfl, h'⟩ := T.hinj _ _ _ _ (by omega) (by omega) (by omega) (by omega) e2; omega)
    | (obtain ⟨rfl, h'⟩ := T.hinj _ _ _ _ (by omega) (by omega) (by omega) (by omega) e2.symm
       omega)

/-- `b` and an internal vertex form a pair only for the last vertex of a path. -/
theorem not_pair_b_int {i : Fin 3} {t : ℕ} (ht : 1 ≤ t) (htk : t < T.k i) :
    ¬ T.Pair T.b (T.p i t) := by
  rintro (⟨l, u, h1, h2, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ | ⟨l, h1, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ |
    ⟨l, h1, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ | ⟨-, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩)
  all_goals first
    | exact absurd e1 T.hab | exact absurd e1.symm T.hab
    | exact absurd e2 T.hab | exact absurd e2.symm T.hab
    | exact T.hpa _ _ (by omega) (by omega) e1 | exact T.hpa _ _ (by omega) (by omega) e1.symm
    | exact T.hpa _ _ (by omega) (by omega) e2 | exact T.hpa _ _ (by omega) (by omega) e2.symm
    | exact T.hpb _ _ (by omega) (by omega) e1 | exact T.hpb _ _ (by omega) (by omega) e1.symm
    | exact T.hpb _ _ (by omega) (by omega) e2 | exact T.hpb _ _ (by omega) (by omega) e2.symm
    | (obtain ⟨rfl, h'⟩ := T.hinj _ _ _ _ (by omega) (by omega) (by omega) (by omega) e1; omega)
    | (obtain ⟨rfl, h'⟩ := T.hinj _ _ _ _ (by omega) (by omega) (by omega) (by omega) e1.symm
       omega)
    | (obtain ⟨rfl, h'⟩ := T.hinj _ _ _ _ (by omega) (by omega) (by omega) (by omega) e2; omega)
    | (obtain ⟨rfl, h'⟩ := T.hinj _ _ _ _ (by omega) (by omega) (by omega) (by omega) e2.symm
       omega)

end Theta

/-! ## Dual vectors of a chain -/

/-- Coefficients of the vector dual to the first chain vector. -/
def dA (k t : ℕ) : ℝ := 2 * ((k : ℝ) - t) / (k + 1)

/-- Coefficients of the vector dual to the last chain vector. -/
def dB (k t : ℕ) : ℝ := 2 * ((t : ℝ) + 1) / (k + 1)

section Dual

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Unit vectors `u 0, …, u (k-1)`, consecutive inner products `-1/2`, other pairs orthogonal. -/
def IsChain (u : ℕ → F) (k : ℕ) : Prop :=
  (∀ s, s < k → ⟪u s, u s⟫_ℝ = 1) ∧ (∀ s, s + 1 < k → ⟪u s, u (s + 1)⟫_ℝ = -1 / 2) ∧
    ∀ s t, t < k → s + 2 ≤ t → ⟪u s, u t⟫_ℝ = 0

theorem IsChain.inner {u : ℕ → F} {k : ℕ} (hu : IsChain u k) {s t : ℕ} (hs : s < k)
    (ht : t < k) :
    ⟪u s, u t⟫_ℝ = (if t = s then 1 else 0) - (1 / 2) * (if t = s + 1 then 1 else 0) -
      (1 / 2) * (if t + 1 = s then 1 else 0) := by
  rcases lt_trichotomy s t with h | rfl | h
  · by_cases h1 : t = s + 1
    · subst h1; rw [hu.2.1 s ht]
      split_ifs <;> first | omega | norm_num
    · rw [hu.2.2 s t ht (by omega)]
      split_ifs <;> first | omega | norm_num
  · rw [hu.1 s hs]
    split_ifs <;> first | omega | norm_num
  · by_cases h1 : s = t + 1
    · subst h1; rw [real_inner_comm, hu.2.1 t hs]
      split_ifs <;> first | omega | norm_num
    · rw [real_inner_comm, hu.2.2 t s hs (by omega)]
      split_ifs <;> first | omega | norm_num

/-- The sum `∑_t c_t ⟪u_s, u_t⟫` over a chain. -/
theorem IsChain.inner_sum {u : ℕ → F} {k : ℕ} (hu : IsChain u k) (c : ℕ → ℝ) {s : ℕ}
    (hs : s < k) :
    ⟪u s, ∑ t ∈ Finset.range k, c t • u t⟫_ℝ =
      c s - (1 / 2) * (if s + 1 < k then c (s + 1) else 0) -
        (1 / 2) * (if 1 ≤ s then c (s - 1) else 0) := by
  rw [_root_.inner_sum]
  have hterm : ∀ t ∈ Finset.range k, ⟪u s, c t • u t⟫_ℝ = (if t = s then c t else 0) -
      (if t = s + 1 then c t / 2 else 0) - (if t + 1 = s then c t / 2 else 0) := by
    intro t ht
    rw [real_inner_smul_right, hu.inner hs (Finset.mem_range.1 ht)]
    split_ifs <;> first | omega | ring
  have e3 : ∑ t ∈ Finset.range k, (if t + 1 = s then c t / 2 else 0) =
      (1 / 2) * (if 1 ≤ s then c (s - 1) else 0) := by
    by_cases h1 : 1 ≤ s
    · rw [Finset.sum_eq_single (s - 1)]
      · rw [if_pos (show s - 1 + 1 = s by omega), if_pos h1]; ring
      · intro t _ ht; exact if_neg (by omega)
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · rw [Finset.sum_eq_zero fun t _ => if_neg (by omega), if_neg h1]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib, e3]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_range, hs, if_true]
  split_ifs <;> ring

/-- **The dual of the first chain vector.** -/
theorem inner_dualA {u : ℕ → F} {k : ℕ} (hu : IsChain u k) {s : ℕ} (hs : s < k) :
    ⟪u s, ∑ t ∈ Finset.range k, dA k t • u t⟫_ℝ = if s = 0 then 1 else 0 := by
  rw [hu.inner_sum (dA k) hs]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have e1 : (if s + 1 < k then dA k (s + 1) else 0) = dA k (s + 1) := by
    by_cases h : s + 1 < k
    · rw [if_pos h]
    · rw [if_neg h, show s + 1 = k by omega]
      unfold dA; simp
  rw [e1]
  by_cases h0 : s = 0
  · subst h0
    rw [if_neg (show ¬ (1 ≤ 0) by omega), if_pos rfl]
    unfold dA; push_cast
    field_simp
    try ring
  · rw [if_pos (show 1 ≤ s by omega), if_neg h0]
    unfold dA; rw [Nat.cast_sub (show 1 ≤ s by omega)]; push_cast
    field_simp
    try ring

/-- **The dual of the last chain vector.** -/
theorem inner_dualB {u : ℕ → F} {k : ℕ} (hu : IsChain u k) {s : ℕ} (hs : s < k) :
    ⟪u s, ∑ t ∈ Finset.range k, dB k t • u t⟫_ℝ = if s + 1 = k then 1 else 0 := by
  rw [hu.inner_sum (dB k) hs]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  by_cases h1 : s + 1 < k <;> by_cases h2 : 1 ≤ s
  · rw [if_pos h1, if_pos h2, if_neg (show ¬ (s + 1 = k) by omega)]
    unfold dB; rw [Nat.cast_sub h2]; push_cast
    field_simp
    try ring
  · rw [if_pos h1, if_neg h2, if_neg (show ¬ (s + 1 = k) by omega)]
    obtain rfl : s = 0 := by omega
    unfold dB; push_cast
    field_simp
    try ring
  · rw [if_neg h1, if_pos h2, if_pos (show s + 1 = k by omega)]
    have hks : (k : ℝ) = s + 1 := by exact_mod_cast (show k = s + 1 by omega)
    unfold dB; rw [Nat.cast_sub h2, hks]; push_cast
    field_simp
    try ring
  · rw [if_neg h1, if_neg h2, if_pos (show s + 1 = k by omega)]
    obtain rfl : s = 0 := by omega
    obtain rfl : k = 1 := by omega
    unfold dB; norm_num

theorem sum_smul_inner (u : ℕ → F) (k : ℕ) (c : ℕ → ℝ) (w : F) :
    ⟪∑ t ∈ Finset.range k, c t • u t, w⟫_ℝ = ∑ t ∈ Finset.range k, c t * ⟪u t, w⟫_ℝ := by
  rw [sum_inner]; simp only [real_inner_smul_left]

/-- `‖f‖² = 2k/(k+1)`. -/
theorem dualA_self {u : ℕ → F} {k : ℕ} (hu : IsChain u k) (hk : 1 ≤ k) :
    ⟪∑ t ∈ Finset.range k, dA k t • u t, ∑ t ∈ Finset.range k, dA k t • u t⟫_ℝ =
      2 * k / (k + 1) := by
  rw [sum_smul_inner, Finset.sum_congr rfl fun t ht => by
    rw [inner_dualA hu (Finset.mem_range.1 ht)]]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range,
    if_pos (show 0 < k by omega)]
  unfold dA; push_cast; ring

/-- `‖g‖² = 2k/(k+1)`. -/
theorem dualB_self {u : ℕ → F} {k : ℕ} (hu : IsChain u k) (hk : 1 ≤ k) :
    ⟪∑ t ∈ Finset.range k, dB k t • u t, ∑ t ∈ Finset.range k, dB k t • u t⟫_ℝ =
      2 * k / (k + 1) := by
  rw [sum_smul_inner, Finset.sum_congr rfl fun t ht => by
    rw [inner_dualB hu (Finset.mem_range.1 ht)]]
  rw [Finset.sum_eq_single (k - 1)]
  · rw [if_pos (by omega)]; unfold dB; rw [Nat.cast_sub hk]; push_cast; ring
  · intro t _ ht; rw [if_neg (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- `⟪f, g⟫ = 2/(k+1)`: the corner `q`. -/
theorem dualA_dualB {u : ℕ → F} {k : ℕ} (hu : IsChain u k) (hk : 1 ≤ k) :
    ⟪∑ t ∈ Finset.range k, dA k t • u t, ∑ t ∈ Finset.range k, dB k t • u t⟫_ℝ =
      2 / (k + 1) := by
  rw [sum_smul_inner, Finset.sum_congr rfl fun t ht => by
    rw [inner_dualB hu (Finset.mem_range.1 ht)]]
  rw [Finset.sum_eq_single (k - 1)]
  · rw [if_pos (by omega)]; unfold dA; rw [Nat.cast_sub hk]; push_cast; ring
  · intro t _ ht; rw [if_neg (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

end Dual

end PSDPowered
