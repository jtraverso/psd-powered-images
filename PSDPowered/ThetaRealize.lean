/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.ThetaObstruction

/-!
# Realizing magnitudes on a theta subgraph (Paper III, §4.3)

Explicit Gram vectors in `ℝ^(V ⊕ Fin 4)`: the internal vertices of path `i` get
`(e_{i,t-1} - e_{i,t})/√2` (`e_{i,0}` an extra coordinate, `e_{i,t}` the coordinate of `p i t`),
`a` gets `∑ αᵢ fᵢ` and `b` gets `∑ βᵢ gᵢ + ρ e_extra` (dual vectors of the paths), every other
vertex its own coordinate vector. `PSDPowered.Theta.realize`: when `a` is tight and the forced
value `∑ αᵢ βᵢ qᵢ` vanishes in the absence of a direct edge `ab`, the resulting correction is
feasible, has magnitude `1/2` on the internal path edges, `|αᵢ|` on `a pᵢ₁`, `|βᵢ|` on
`pᵢₖ b`, the forced value on `ab`, and zero on every other pair.
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Coordinate vectors of `ℝ^(V ⊕ Fin 4)`. -/
def ev (x : V ⊕ Fin 4) : EuclideanSpace ℝ (V ⊕ Fin 4) := EuclideanSpace.single x 1

theorem inner_ev (x y : V ⊕ Fin 4) : ⟪ev x, ev y⟫_ℝ = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h; simp [ev, EuclideanSpace.inner_single_left]
  · simp [ev, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, h]

/-- Orthogonal combinations over `Fin 3`. -/
theorem inner_sum_three {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (c : Fin 3 → ℝ) (f : Fin 3 → F) (hff : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0) :
    ⟪∑ i, c i • f i, ∑ i, c i • f i⟫_ℝ = ∑ i, c i ^ 2 * ⟪f i, f i⟫_ℝ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right]; ring
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, hff i j (Ne.symm hji)]; ring
  · simp

/-- The extra coordinate. -/
abbrev extra : V ⊕ Fin 4 := Sum.inr (Fin.last 3)

namespace Theta

variable {G : SimpleGraph V} (T : Theta G)

theorem pair_adj {v w : V} (h : T.Pair v w) : G.Adj v w := by
  rcases h with ⟨i, t, h1, h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨i, h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact T.adj_p i t h1 h2
  · exact (T.adj_p i t h1 h2).symm
  · exact T.adj_a i h1
  · exact (T.adj_a i h1).symm
  · exact T.adj_b i h1
  · exact (T.adj_b i h1).symm
  · exact T.adj_ab hd
  · exact (T.adj_ab hd).symm

/-- The coordinate `e_{i,t}`. -/
def node (i : Fin 3) (t : ℕ) : V ⊕ Fin 4 :=
  if t = 0 then Sum.inr i.castSucc else Sum.inl (T.p i t)

theorem node_eq_iff {i j : Fin 3} {t s : ℕ} (ht : t ≤ T.k i) (hs : s ≤ T.k j) :
    T.node i t = T.node j s ↔ i = j ∧ t = s := by
  constructor
  · intro h
    unfold node at h
    by_cases h1 : t = 0 <;> by_cases h2 : s = 0 <;> simp [h1, h2] at h
    · exact ⟨h, by omega⟩
    · exact T.hinj i j t s (by omega) ht (by omega) hs h
  · rintro ⟨rfl, rfl⟩; rfl

theorem ite_node_same {i : Fin 3} {s t : ℕ} (hs : s ≤ T.k i) (ht : t ≤ T.k i) :
    (if T.node i s = T.node i t then (1 : ℝ) else 0) = if s = t then 1 else 0 := by
  by_cases h : s = t
  · rw [if_pos ((T.node_eq_iff hs ht).2 ⟨rfl, h⟩), if_pos h]
  · rw [if_neg (fun h' => h ((T.node_eq_iff hs ht).1 h').2), if_neg h]

theorem ite_node_cross {i j : Fin 3} (hij : i ≠ j) {s t : ℕ} (hs : s ≤ T.k i) (ht : t ≤ T.k j) :
    (if T.node i s = T.node j t then (1 : ℝ) else 0) = 0 :=
  if_neg fun h' => hij ((T.node_eq_iff hs ht).1 h').1

theorem node_ne_extra (i : Fin 3) (t : ℕ) : T.node i t ≠ extra := by
  unfold node
  split_ifs
  · intro h; exact (Fin.castSucc_lt_last i).ne (Sum.inr.inj h)
  · exact Sum.inl_ne_inr

theorem node_ne_inl {v : V} (hv : ¬ T.Int v) {i : Fin 3} {t : ℕ} (ht : t ≤ T.k i) :
    T.node i t ≠ Sum.inl v := by
  unfold node
  split_ifs with h0
  · exact Sum.inr_ne_inl
  · intro h; exact hv ⟨(i, t), by omega, ht, Sum.inl.inj h⟩

/-- The chain vectors of path `i`: `(e_{i,t} - e_{i,t+1})/√2`, for the vertex `p i (t+1)`. -/
def uu (i : Fin 3) (t : ℕ) : EuclideanSpace ℝ (V ⊕ Fin 4) :=
  Real.sqrt (1 / 2) • (ev (T.node i t) - ev (T.node i (t + 1)))

theorem sqrt_half_sq : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 :=
  Real.mul_self_sqrt (by norm_num)

theorem inner_uu_same {i : Fin 3} {s t : ℕ} (hs : s < T.k i) (ht : t < T.k i) :
    ⟪T.uu i s, T.uu i t⟫_ℝ = 1 / 2 * ((if s = t then 1 else 0) - (if s = t + 1 then 1 else 0) -
      (if s + 1 = t then 1 else 0) + (if s + 1 = t + 1 then 1 else 0)) := by
  unfold uu
  rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    inner_sub_right, inner_ev, inner_ev, inner_ev, inner_ev, T.ite_node_same hs.le ht.le,
    T.ite_node_same hs.le (show t + 1 ≤ T.k i by omega),
    T.ite_node_same (show s + 1 ≤ T.k i by omega) ht.le,
    T.ite_node_same (show s + 1 ≤ T.k i by omega) (show t + 1 ≤ T.k i by omega),
    ← mul_assoc, sqrt_half_sq]
  ring

theorem inner_uu_cross {i j : Fin 3} (hij : i ≠ j) {s t : ℕ} (hs : s < T.k i) (ht : t < T.k j) :
    ⟪T.uu i s, T.uu j t⟫_ℝ = 0 := by
  unfold uu
  rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    inner_sub_right, inner_ev, inner_ev, inner_ev, inner_ev, T.ite_node_cross hij hs.le ht.le,
    T.ite_node_cross hij hs.le (show t + 1 ≤ T.k j by omega),
    T.ite_node_cross hij (show s + 1 ≤ T.k i by omega) ht.le,
    T.ite_node_cross hij (show s + 1 ≤ T.k i by omega) (show t + 1 ≤ T.k j by omega)]
  ring

theorem isChain_uu (i : Fin 3) : IsChain (T.uu i) (T.k i) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s t ht hst => ?_⟩
  · rw [T.inner_uu_same hs hs]
    split_ifs <;> first | omega | norm_num
  · rw [T.inner_uu_same (by omega) hs]
    split_ifs <;> first | omega | norm_num
  · rw [T.inner_uu_same (by omega) ht]
    split_ifs <;> first | omega | norm_num

theorem inner_ev_uu {x : V ⊕ Fin 4} {i : Fin 3} {s : ℕ} (h1 : x ≠ T.node i s)
    (h2 : x ≠ T.node i (s + 1)) : ⟪ev x, T.uu i s⟫_ℝ = 0 := by
  unfold uu
  rw [real_inner_smul_right, inner_sub_right, inner_ev, inner_ev, if_neg h1, if_neg h2]
  ring

/-- Dual of the first chain vector. -/
def fA (i : Fin 3) : EuclideanSpace ℝ (V ⊕ Fin 4) :=
  ∑ t ∈ Finset.range (T.k i), dA (T.k i) t • T.uu i t

/-- Dual of the last chain vector. -/
def gB (i : Fin 3) : EuclideanSpace ℝ (V ⊕ Fin 4) :=
  ∑ t ∈ Finset.range (T.k i), dB (T.k i) t • T.uu i t

/-- The vector of `a`. -/
def wa (α : Fin 3 → ℝ) : EuclideanSpace ℝ (V ⊕ Fin 4) := ∑ i, α i • T.fA i

/-- The vector of `b`. -/
def wb (β : Fin 3 → ℝ) (ρ : ℝ) : EuclideanSpace ℝ (V ⊕ Fin 4) :=
  ∑ i, β i • T.gB i + ρ • ev extra

theorem uu_sum_cross {i j : Fin 3} (hij : i ≠ j) {s : ℕ} (hs : s < T.k i) (c : ℕ → ℝ) :
    ⟪T.uu i s, ∑ t ∈ Finset.range (T.k j), c t • T.uu j t⟫_ℝ = 0 := by
  rw [inner_sum]
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [real_inner_smul_right, T.inner_uu_cross hij hs (Finset.mem_range.1 ht), mul_zero]

theorem uu_wa (α : Fin 3 → ℝ) {i : Fin 3} {s : ℕ} (hs : s < T.k i) :
    ⟪T.uu i s, T.wa α⟫_ℝ = if s = 0 then α i else 0 := by
  unfold wa
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_right]
    unfold fA
    rw [inner_dualA (T.isChain_uu i) hs]
    split_ifs <;> ring
  · intro j _ hji
    rw [real_inner_smul_right]
    unfold fA
    rw [T.uu_sum_cross (Ne.symm hji) hs, mul_zero]
  · simp

theorem uu_extra {i : Fin 3} {s : ℕ} : ⟪T.uu i s, ev extra⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact T.inner_ev_uu (T.node_ne_extra i s).symm (T.node_ne_extra i (s + 1)).symm

theorem uu_wb (β : Fin 3 → ℝ) (ρ : ℝ) {i : Fin 3} {s : ℕ} (hs : s < T.k i) :
    ⟪T.uu i s, T.wb β ρ⟫_ℝ = if s + 1 = T.k i then β i else 0 := by
  unfold wb
  rw [inner_add_right, real_inner_smul_right, T.uu_extra, mul_zero, add_zero, inner_sum,
    Finset.sum_eq_single i]
  · rw [real_inner_smul_right]
    unfold gB
    rw [inner_dualB (T.isChain_uu i) hs]
    split_ifs <;> ring
  · intro j _ hji
    rw [real_inner_smul_right]
    unfold gB
    rw [T.uu_sum_cross (Ne.symm hji) hs, mul_zero]
  · simp

theorem sum_cross {i j : Fin 3} (hij : i ≠ j) (c d : ℕ → ℝ) :
    ⟪∑ s ∈ Finset.range (T.k i), c s • T.uu i s,
      ∑ t ∈ Finset.range (T.k j), d t • T.uu j t⟫_ℝ = 0 :=
  inner_sums_orth c d fun s t hs ht => T.inner_uu_cross hij hs ht

theorem fA_self (i : Fin 3) : ⟪T.fA i, T.fA i⟫_ℝ = 2 * T.k i / (T.k i + 1) := by
  rcases Nat.eq_zero_or_pos (T.k i) with h0 | h0
  · simp [fA, h0]
  · exact dualA_self (T.isChain_uu i) h0

theorem gB_self (i : Fin 3) : ⟪T.gB i, T.gB i⟫_ℝ = 2 * T.k i / (T.k i + 1) := by
  rcases Nat.eq_zero_or_pos (T.k i) with h0 | h0
  · simp [gB, h0]
  · exact dualB_self (T.isChain_uu i) h0

theorem wa_self (α : Fin 3 → ℝ) :
    ⟪T.wa α, T.wa α⟫_ℝ = ∑ i, α i ^ 2 * (2 * T.k i / (T.k i + 1)) := by
  unfold wa
  rw [inner_sum_three α T.fA fun i j h => T.sum_cross h _ _]
  simp only [T.fA_self]

theorem gB_extra (i : Fin 3) : ⟪T.gB i, ev extra⟫_ℝ = 0 := by
  unfold gB
  rw [sum_inner]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [real_inner_smul_left, T.uu_extra, mul_zero]

theorem wb_self (β : Fin 3 → ℝ) (ρ : ℝ) :
    ⟪T.wb β ρ, T.wb β ρ⟫_ℝ = ∑ i, β i ^ 2 * (2 * T.k i / (T.k i + 1)) + ρ ^ 2 := by
  unfold wb
  have hx : ⟪∑ i, β i • T.gB i, ev extra⟫_ℝ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [real_inner_smul_left, T.gB_extra, mul_zero]
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, hx,
    real_inner_comm (∑ i, β i • T.gB i) (ev extra), hx, inner_ev, if_pos rfl,
    inner_sum_three β T.gB fun i j h => T.sum_cross h _ _]
  simp only [T.gB_self]
  ring

/-- Coordinates of vertices which are not internal see no chain vector. -/
theorem inl_uu {v : V} (hv : ¬ T.Int v) {i : Fin 3} {s : ℕ} (hs : s < T.k i) :
    ⟪ev (Sum.inl v), T.uu i s⟫_ℝ = 0 :=
  T.inner_ev_uu (T.node_ne_inl hv hs.le).symm (T.node_ne_inl hv (by omega)).symm

theorem inl_sum {v : V} (hv : ¬ T.Int v) (i : Fin 3) (c : ℕ → ℝ) :
    ⟪ev (Sum.inl v), ∑ t ∈ Finset.range (T.k i), c t • T.uu i t⟫_ℝ = 0 := by
  rw [inner_sum]
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [real_inner_smul_right, T.inl_uu hv (Finset.mem_range.1 ht), mul_zero]

theorem inl_wa {v : V} (hv : ¬ T.Int v) (α : Fin 3 → ℝ) : ⟪ev (Sum.inl v), T.wa α⟫_ℝ = 0 := by
  unfold wa
  rw [inner_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [real_inner_smul_right]
  unfold fA
  rw [T.inl_sum hv, mul_zero]

theorem inl_wb {v : V} (hv : ¬ T.Int v) (β : Fin 3 → ℝ) (ρ : ℝ) :
    ⟪ev (Sum.inl v), T.wb β ρ⟫_ℝ = 0 := by
  unfold wb
  rw [inner_add_right, inner_sum, real_inner_smul_right, inner_ev, if_neg Sum.inl_ne_inr,
    mul_zero, add_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [real_inner_smul_right]
  unfold gB
  rw [T.inl_sum hv, mul_zero]

/-! ## The vertex vectors -/

open Classical in
/-- The Gram vectors of the realization. -/
def vec (α β : Fin 3 → ℝ) (ρ : ℝ) (v : V) : EuclideanSpace ℝ (V ⊕ Fin 4) :=
  if v = T.a then T.wa α else if v = T.b then T.wb β ρ else
    if h : T.Int v then T.uu h.choose.1 (h.choose.2 - 1) else ev (Sum.inl v)

variable (α β : Fin 3 → ℝ) (ρ : ℝ)

theorem vec_a : T.vec α β ρ T.a = T.wa α := by
  unfold vec; rw [if_pos rfl]

theorem vec_b : T.vec α β ρ T.b = T.wb β ρ := by
  unfold vec; rw [if_neg T.hab.symm, if_pos rfl]

theorem vec_int {i : Fin 3} {t : ℕ} (ht : 1 ≤ t) (htk : t ≤ T.k i) :
    T.vec α β ρ (T.p i t) = T.uu i (t - 1) := by
  unfold vec
  rw [if_neg (T.hpa i t ht htk), if_neg (T.hpb i t ht htk)]
  have h : T.Int (T.p i t) := ⟨(i, t), ht, htk, rfl⟩
  rw [dif_pos h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  obtain ⟨e1, e2⟩ := T.hinj _ _ _ _ h1 h2 ht htk h3
  rw [e1, e2]

theorem vec_other {v : V} (ha : v ≠ T.a) (hb : v ≠ T.b) (hv : ¬ T.Int v) :
    T.vec α β ρ v = ev (Sum.inl v) := by
  unfold vec; rw [if_neg ha, if_neg hb, dif_neg hv]

theorem kind (v : V) : v = T.a ∨ v = T.b ∨ (∃ i t, 1 ≤ t ∧ t ≤ T.k i ∧ v = T.p i t) ∨
    (v ≠ T.a ∧ v ≠ T.b ∧ ¬ T.Int v) := by
  by_cases ha : v = T.a
  · exact Or.inl ha
  by_cases hb : v = T.b
  · exact Or.inr (Or.inl hb)
  by_cases hv : T.Int v
  · obtain ⟨⟨i, t⟩, h1, h2, h3⟩ := hv
    exact Or.inr (Or.inr (Or.inl ⟨i, t, h1, h2, h3.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨ha, hb, hv⟩))

/-- The forced value of `⟪w_a, w_b⟫`. -/
def forced (k : Fin 3 → ℕ) (α β : Fin 3 → ℝ) : ℝ :=
  ∑ i, (if k i = 0 then 0 else α i * β i * (2 / (k i + 1)))

variable {α β ρ}

theorem wa_wb (htight : ∑ i, α i ^ 2 * (2 * T.k i / (T.k i + 1)) = 1) :
    ⟪T.wa α, T.wb β ρ⟫_ℝ = forced T.k α β :=
  theta_relation T.uu T.k T.isChain_uu (fun i j h s t hs ht => T.inner_uu_cross h hs ht)
    (by rw [T.wa_self, htight]) α β
    (fun i s hs => by rw [real_inner_comm, T.uu_wa α hs])
    (fun i s hs => by rw [real_inner_comm, T.uu_wb β ρ hs]) htight

/-- **Orthogonality of the non-pairs.** -/
theorem vec_orth (htight : ∑ i, α i ^ 2 * (2 * T.k i / (T.k i + 1)) = 1)
    (hforced : (∀ i, T.k i ≠ 0) → forced T.k α β = 0) {v w : V} (hvw : v ≠ w)
    (hnp : ¬ T.Pair v w) : ⟪T.vec α β ρ v, T.vec α β ρ w⟫_ℝ = 0 := by
  have hab : ¬ T.Pair T.a T.b → forced T.k α β = 0 := fun h => hforced fun i hi =>
    h (Or.inr (Or.inr (Or.inr ⟨⟨i, hi⟩, Or.inl ⟨rfl, rfl⟩⟩)))
  have haI : ∀ j s, 1 ≤ s → s ≤ T.k j → ¬ T.Pair T.a (T.p j s) →
      ⟪T.wa α, T.uu j (s - 1)⟫_ℝ = 0 := by
    intro j s hs hsk hn
    rw [real_inner_comm, T.uu_wa α (by omega), if_neg]
    intro h0
    exact hn (Or.inr (Or.inl ⟨j, by omega, Or.inl ⟨rfl, by rw [show s = 1 by omega]⟩⟩))
  have hbI : ∀ j s, 1 ≤ s → s ≤ T.k j → ¬ T.Pair T.b (T.p j s) →
      ⟪T.wb β ρ, T.uu j (s - 1)⟫_ℝ = 0 := by
    intro j s hs hsk hn
    rw [real_inner_comm, T.uu_wb β ρ (by omega), if_neg]
    intro h0
    exact hn (Or.inr (Or.inr (Or.inl ⟨j, by omega,
      Or.inr ⟨by rw [show s = T.k j by omega], rfl⟩⟩)))
  have hII : ∀ i t j s, 1 ≤ t → t ≤ T.k i → 1 ≤ s → s ≤ T.k j → T.p i t ≠ T.p j s →
      ¬ T.Pair (T.p i t) (T.p j s) → ⟪T.uu i (t - 1), T.uu j (s - 1)⟫_ℝ = 0 := by
    intro i t j s ht htk hs hsk hne hn
    by_cases hij : i = j
    · subst hij
      have hts : t ≠ s := fun h => hne (h ▸ rfl)
      have h1 : s ≠ t + 1 := fun h =>
        hn (Or.inl ⟨i, t, ht, by omega, Or.inl ⟨rfl, by rw [h]⟩⟩)
      have h2 : t ≠ s + 1 := fun h =>
        hn (Or.inl ⟨i, s, hs, by omega, Or.inr ⟨rfl, by rw [h]⟩⟩)
      rw [T.inner_uu_same (by omega) (by omega)]
      split_ifs <;> first | omega | norm_num
    · exact T.inner_uu_cross hij (by omega) (by omega)
  have hsymm : ∀ x y : V, ¬ T.Pair x y → ¬ T.Pair y x := fun x y h h' => h (T.pair_symm h')
  rcases T.kind v with rfl | rfl | ⟨i, t, ht, htk, rfl⟩ | ⟨hva, hvb, hvi⟩ <;>
    rcases T.kind w with rfl | rfl | ⟨j, s, hs, hsk, rfl⟩ | ⟨hwa, hwb, hwi⟩
  · exact absurd rfl hvw
  · rw [T.vec_a, T.vec_b, T.wa_wb htight, hab hnp]
  · rw [T.vec_a, T.vec_int α β ρ hs hsk]; exact haI j s hs hsk hnp
  · rw [T.vec_a, T.vec_other α β ρ hwa hwb hwi, real_inner_comm, T.inl_wa hwi]
  · rw [T.vec_b, T.vec_a, real_inner_comm, T.wa_wb htight, hab (hsymm _ _ hnp)]
  · exact absurd rfl hvw
  · rw [T.vec_b, T.vec_int α β ρ hs hsk]; exact hbI j s hs hsk hnp
  · rw [T.vec_b, T.vec_other α β ρ hwa hwb hwi, real_inner_comm, T.inl_wb hwi]
  · rw [T.vec_int α β ρ ht htk, T.vec_a, real_inner_comm]
    exact haI i t ht htk (hsymm _ _ hnp)
  · rw [T.vec_int α β ρ ht htk, T.vec_b, real_inner_comm]
    exact hbI i t ht htk (hsymm _ _ hnp)
  · rw [T.vec_int α β ρ ht htk, T.vec_int α β ρ hs hsk]
    exact hII i t j s ht htk hs hsk hvw hnp
  · rw [T.vec_int α β ρ ht htk, T.vec_other α β ρ hwa hwb hwi, real_inner_comm,
      T.inl_uu hwi (by omega)]
  · rw [T.vec_other α β ρ hva hvb hvi, T.vec_a, T.inl_wa hvi]
  · rw [T.vec_other α β ρ hva hvb hvi, T.vec_b, T.inl_wb hvi]
  · rw [T.vec_other α β ρ hva hvb hvi, T.vec_int α β ρ hs hsk, T.inl_uu hvi (by omega)]
  · rw [T.vec_other α β ρ hva hvb hvi, T.vec_other α β ρ hwa hwb hwi, inner_ev,
      if_neg (fun h => hvw (Sum.inl.inj h))]

theorem vec_unit (htight : ∑ i, α i ^ 2 * (2 * T.k i / (T.k i + 1)) = 1)
    (hρ : ∑ i, β i ^ 2 * (2 * T.k i / (T.k i + 1)) + ρ ^ 2 = 1) (v : V) :
    ⟪T.vec α β ρ v, T.vec α β ρ v⟫_ℝ = 1 := by
  rcases T.kind v with rfl | rfl | ⟨i, t, ht, htk, rfl⟩ | ⟨hva, hvb, hvi⟩
  · rw [T.vec_a, T.wa_self, htight]
  · rw [T.vec_b, T.wb_self, hρ]
  · rw [T.vec_int α β ρ ht htk]; exact (T.isChain_uu i).1 _ (by omega)
  · rw [T.vec_other α β ρ hva hvb hvi, inner_ev, if_pos rfl]

/-- **Realization on a theta.** -/
theorem realize (htight : ∑ i, α i ^ 2 * (2 * T.k i / (T.k i + 1)) = 1)
    (hρ : ∑ i, β i ^ 2 * (2 * T.k i / (T.k i + 1)) + ρ ^ 2 = 1)
    (hforced : (∀ i, T.k i ≠ 0) → forced T.k α β = 0) :
    ∃ A : Matrix V V ℝ, Feasible G A ∧
      (∀ i t, 1 ≤ t → t < T.k i → |A (T.p i t) (T.p i (t + 1))| = 1 / 2) ∧
      (∀ i, 1 ≤ T.k i → A T.a (T.p i 1) = α i) ∧
      (∀ i, 1 ≤ T.k i → A (T.p i (T.k i)) T.b = β i) ∧
      A T.a T.b = forced T.k α β ∧ (∀ v w, ¬ T.Pair v w → A v w = 0) := by
  have hw1 := T.vec_unit htight hρ
  have horth : ∀ v w, v ≠ w → ¬ G.Adj v w → ⟪T.vec α β ρ v, T.vec α β ρ w⟫_ℝ = 0 :=
    fun v w hvw hG => T.vec_orth htight hforced hvw fun h => hG (T.pair_adj h)
  refine ⟨corr (T.vec α β ρ), feasible_corr G hw1 horth, fun i t ht htk => ?_, fun i hi => ?_,
    fun i hi => ?_, ?_, fun v w hn => ?_⟩
  · have hne : T.p i t ≠ T.p i (t + 1) := fun h => by
      have := T.hinj _ _ _ _ ht htk.le (by omega) htk h; omega
    simp only [corr, if_neg hne]
    rw [T.vec_int α β ρ ht htk.le, T.vec_int α β ρ (by omega) htk,
      show t + 1 - 1 = t - 1 + 1 by omega, (T.isChain_uu i).2.1 (t - 1) (by omega)]
    norm_num
  · simp only [corr, if_neg (T.hpa i 1 le_rfl hi).symm]
    rw [T.vec_a, T.vec_int α β ρ le_rfl hi, real_inner_comm, T.uu_wa α (by omega), if_pos rfl]
  · simp only [corr, if_neg (T.hpb i _ hi le_rfl)]
    rw [T.vec_b, T.vec_int α β ρ hi le_rfl, T.uu_wb β ρ (by omega), if_pos (by omega)]
  · simp only [corr, if_neg T.hab]
    rw [T.vec_a, T.vec_b, T.wa_wb htight]
  · simp only [corr]
    split_ifs with h
    · rfl
    · exact T.vec_orth htight hforced h hn

end Theta

end PSDPowered
