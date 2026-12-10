/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.ThetaChain
public import PSDPowered.Blocks

/-!
# Theta-free nonseparable sets are induced cycles (Paper III, §4.3)

A graph without theta subgraph is a cactus. The graph-theoretic core:

* `PSDPowered.exists_walk`, `PSDPowered.exists_path_to`: walks inside a connected vertex set, and
  a shortest walk to a target set (injective, meeting the target only at its end).
* `PSDPowered.IsCyc`: a (not necessarily induced) cycle `v 0, …, v m`; `PSDPowered.IsCyc.rot`:
  rotations.
* `PSDPowered.theta_of_cyc_ear`: a cycle together with an extra path between two of its vertices
  (internally outside the cycle; a chord if it has no internal vertex) is a theta subgraph.
* `PSDPowered.isCycleSet_of_nonsep`: in a theta-free graph, every nonseparable vertex set with
  at least three vertices is the vertex set of an induced cycle (ear argument: a cycle through a
  vertex and two of its neighbours; a chord or an ear would give a theta).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Walks and shortest paths -/

/-- A walk `p 0, …, p k` with `k` steps inside `S`. -/
def IsWalkIn (G : SimpleGraph V) (S : Finset V) (k : ℕ) (p : ℕ → V) : Prop :=
  (∀ t, t ≤ k → p t ∈ S) ∧ ∀ t, t < k → G.Adj (p t) (p (t + 1))

/-- Inside a connected vertex set any two vertices are joined by a walk. -/
theorem exists_walk {G : SimpleGraph V} {S : Finset V} (hS : ConnSet G S) {a b : V} (ha : a ∈ S)
    (hb : b ∈ S) : ∃ k p, IsWalkIn G S k p ∧ p 0 = a ∧ p k = b := by
  classical
  by_contra hne
  let R := S.filter (fun x => ∃ k p, IsWalkIn G S k p ∧ p 0 = a ∧ p k = x)
  have haR : a ∈ R := Finset.mem_filter.2 ⟨ha, 0, fun _ => a,
    ⟨fun _ _ => ha, fun t ht => absurd ht (Nat.not_lt_zero _)⟩, rfl, rfl⟩
  have hbR : b ∈ S \ R := Finset.mem_sdiff.2 ⟨hb, fun h => hne (Finset.mem_filter.1 h).2⟩
  obtain ⟨i, hi, j, hj, hij⟩ := hS R (Finset.filter_subset _ _) ⟨a, haR⟩ ⟨b, hbR⟩
  obtain ⟨-, k, p, ⟨hp1, hp2⟩, hp0, hpk⟩ := Finset.mem_filter.1 hi
  obtain ⟨hjS, hjR⟩ := Finset.mem_sdiff.1 hj
  apply hjR
  refine Finset.mem_filter.2 ⟨hjS, k + 1, fun t => if t ≤ k then p t else j, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t _
    by_cases h : t ≤ k
    · simp only [if_pos h]; exact hp1 t h
    · simp only [if_neg h]; exact hjS
  · intro t ht
    by_cases h : t < k
    · simp only [if_pos h.le, if_pos (show t + 1 ≤ k by omega)]; exact hp2 t h
    · have htk : t = k := by omega
      subst htk
      simp only [le_refl, if_true, show ¬ (t + 1 ≤ t) by omega, if_false]
      rw [hpk]; exact hij
  · simp [hp0]
  · simp

/-- A shortest walk from `a` to a target set `T`: injective, and meeting `T` only at its end. -/
theorem exists_path_to {G : SimpleGraph V} {S T : Finset V} {a : V}
    (h : ∃ k p, IsWalkIn G S k p ∧ p 0 = a ∧ p k ∈ T) :
    ∃ k p, IsWalkIn G S k p ∧ p 0 = a ∧ p k ∈ T ∧ (∀ t, t < k → p t ∉ T) ∧
      ∀ i j, i ≤ k → j ≤ k → p i = p j → i = j := by
  classical
  obtain ⟨p, hp, hp0, hpT⟩ := Nat.find_spec h
  refine ⟨Nat.find h, p, hp, hp0, hpT, ?_, ?_⟩
  · intro t ht htT
    exact Nat.find_min h ht
      ⟨p, ⟨fun s hs => hp.1 s (by omega), fun s hs => hp.2 s (by omega)⟩, hp0, htT⟩
  · have key : ∀ i j, i < j → j ≤ Nat.find h → p i = p j → False := by
      intro i j hlt hj hij
      apply Nat.find_min h (show Nat.find h - (j - i) < Nat.find h by omega)
      refine ⟨fun t => if t ≤ i then p t else p (t + (j - i)), ⟨?_, ?_⟩, ?_, ?_⟩
      · intro t ht
        by_cases h' : t ≤ i
        · simp only [if_pos h']; exact hp.1 t (by omega)
        · simp only [if_neg h']; exact hp.1 _ (by omega)
      · intro t ht
        by_cases h1 : t < i
        · simp only [if_pos h1.le, if_pos (show t + 1 ≤ i by omega)]; exact hp.2 t (by omega)
        · by_cases h2 : t = i
          · subst h2
            simp only [le_refl, if_true, show ¬ (t + 1 ≤ t) by omega, if_false]
            rw [hij, show t + 1 + (j - t) = j + 1 by omega]; exact hp.2 j (by omega)
          · simp only [if_neg (show ¬ t ≤ i by omega), if_neg (show ¬ t + 1 ≤ i by omega)]
            rw [show t + 1 + (j - i) = t + (j - i) + 1 by omega]; exact hp.2 _ (by omega)
      · simp [hp0]
      · by_cases h' : Nat.find h - (j - i) ≤ i
        · have hjk : j = Nat.find h := by omega
          have hi' : Nat.find h - (j - i) = i := by omega
          show (if Nat.find h - (j - i) ≤ i then p (Nat.find h - (j - i))
            else p (Nat.find h - (j - i) + (j - i))) ∈ T
          rw [if_pos h', hi', hij, hjk]; exact hpT
        · show (if Nat.find h - (j - i) ≤ i then p (Nat.find h - (j - i))
            else p (Nat.find h - (j - i) + (j - i))) ∈ T
          rw [if_neg h', show Nat.find h - (j - i) + (j - i) = Nat.find h by omega]
          exact hpT
    intro i j hi hj hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · exact key i j h' hj hij
    · exact key j i h' hi hij.symm

/-! ## Cycles and rotations -/

/-- A cycle `v 0 – v 1 – ⋯ – v m – v 0` (`m ≥ 2`, distinct vertices, chords allowed). -/
structure IsCyc (G : SimpleGraph V) (v : ℕ → V) (m : ℕ) : Prop where
  two : 2 ≤ m
  inj : ∀ i j, i ≤ m → j ≤ m → v i = v j → i = j
  adj : ∀ i, i < m → G.Adj (v i) (v (i + 1))
  close : G.Adj (v m) (v 0)

/-- The rotation of a cyclic sequence starting at position `c`. -/
def rot (v : ℕ → V) (m c t : ℕ) : V := if t + c ≤ m then v (t + c) else v (t + c - (m + 1))

theorem rot_eq (v : ℕ → V) {m c : ℕ} (hc : c ≤ m) {t : ℕ} (ht : t ≤ m) :
    ∃ s, s ≤ m ∧ rot v m c t = v s := by
  unfold rot
  split_ifs with h
  · exact ⟨_, h, rfl⟩
  · exact ⟨_, by omega, rfl⟩

theorem IsCyc.rot {G : SimpleGraph V} {v : ℕ → V} {m : ℕ} (hv : IsCyc G v m) {c : ℕ}
    (hc : c ≤ m) : IsCyc G (PSDPowered.rot v m c) m := by
  refine ⟨hv.two, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    unfold PSDPowered.rot at hij
    split_ifs at hij with h1 h2 h2
    · have := hv.inj _ _ h1 h2 hij; omega
    · have := hv.inj _ _ h1 (by omega) hij; omega
    · have := hv.inj _ _ (by omega) h2 hij; omega
    · have := hv.inj _ _ (by omega) (by omega) hij; omega
  · intro i hi
    unfold PSDPowered.rot
    by_cases h1 : i + 1 + c ≤ m
    · rw [if_pos (by omega : i + c ≤ m), if_pos h1, show i + 1 + c = i + c + 1 by omega]
      exact hv.adj _ (by omega)
    · by_cases h2 : i + c = m
      · rw [if_pos (by omega : i + c ≤ m), if_neg h1, h2, show i + 1 + c - (m + 1) = 0 by omega]
        exact hv.close
      · rw [if_neg (by omega : ¬ i + c ≤ m), if_neg h1,
          show i + 1 + c - (m + 1) = i + c - (m + 1) + 1 by omega]
        exact hv.adj _ (by omega)
  · unfold PSDPowered.rot
    by_cases h0 : c = 0
    · subst h0
      simp only [add_zero, le_refl, if_true, zero_le, if_true]
      exact hv.close
    · rw [if_neg (by omega : ¬ m + c ≤ m), if_pos (by omega : 0 + c ≤ m),
        show m + c - (m + 1) = c - 1 by omega, zero_add]
      have := hv.adj (c - 1) (by omega)
      rwa [show c - 1 + 1 = c by omega] at this

/-- `Consec m i j` implies adjacency along a cycle. -/
theorem IsCyc.adj_of_consec {G : SimpleGraph V} {v : ℕ → V} {m : ℕ} (hv : IsCyc G v m) {i j : ℕ}
    (hi : i ≤ m) (hj : j ≤ m) (h : Consec m i j) : G.Adj (v i) (v j) := by
  rcases h with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hv.adj i (by omega)
  · exact (hv.adj j (by omega)).symm
  · exact hv.close.symm
  · exact hv.close

/-! ## Theta subgraphs from a cycle and an ear -/

/-- A cycle and an ear from `v 0` to `v j` give a theta subgraph. -/
theorem theta_of_cyc_ear0 {G : SimpleGraph V} {v : ℕ → V} {m : ℕ} (hv : IsCyc G v m) {j : ℕ}
    (hj1 : 1 ≤ j) (hjm : j ≤ m) {K : ℕ} {e : ℕ → V} (he0 : e 0 = v 0) (heK : e (K + 1) = v j)
    (hadj : ∀ t, t ≤ K → G.Adj (e t) (e (t + 1)))
    (hinj : ∀ t s, 1 ≤ t → t ≤ K → 1 ≤ s → s ≤ K → e t = e s → t = s)
    (hout : ∀ t s, 1 ≤ t → t ≤ K → s ≤ m → e t ≠ v s)
    (hK : K = 0 → ¬ Consec m 0 j) : Nonempty (Theta G) := by
  have h2 := hv.two
  have hvi := hv.inj
  refine ⟨⟨v 0, v j, ![j - 1, m - j, K], ![v, (fun t => v (m + 1 - t)), e], ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro h; have := hvi 0 j (by omega) hjm h; omega
  · intro i i' hi hi'
    fin_cases i <;> fin_cases i' <;> simp at hi hi' ⊢
    · omega
    · exact hK hi' (Or.inl (by omega))
    · omega
    · exact hK hi' (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
    · exact hK hi (Or.inl (by omega))
    · exact hK hi (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
  · intro i i' t s ht1 ht2 hs1 hs2 heq
    fin_cases i <;> fin_cases i' <;> simp at ht2 hs2 heq ⊢
    · exact hvi _ _ (by omega) (by omega) heq
    · have := hvi _ _ (by omega) (by omega) heq; omega
    · exact hout s t hs1 hs2 (by omega) heq.symm
    · have := hvi _ _ (by omega) (by omega) heq; omega
    · have := hvi _ _ (by omega) (by omega) heq; omega
    · exact hout s _ hs1 hs2 (by omega) heq.symm
    · exact hout t s ht1 ht2 (by omega) heq
    · exact hout t _ ht1 ht2 (by omega) heq
    · exact hinj t s ht1 ht2 hs1 hs2 heq
  · intro i t ht1 ht2
    fin_cases i <;> simp at ht2 ⊢
    · intro h; have := hvi _ _ (by omega) (by omega) h; omega
    · intro h; have := hvi _ _ (by omega) (by omega) h; omega
    · exact hout t 0 ht1 ht2 (by omega)
  · intro i t ht1 ht2
    fin_cases i <;> simp at ht2 ⊢
    · intro h; have := hvi _ _ (by omega) (by omega) h; omega
    · intro h; have := hvi _ _ (by omega) (by omega) h; omega
    · exact hout t j ht1 ht2 hjm
  · intro i hi
    fin_cases i <;> simp at hi ⊢
    · exact hv.adj 0 (by omega)
    · exact hv.close.symm
    · rw [← he0]; exact hadj 0 (by omega)
  · intro i t ht1 ht2
    fin_cases i <;> simp at ht2 ⊢
    · exact hv.adj t (by omega)
    · rw [show m + 1 - t = m - t + 1 by omega]; exact (hv.adj (m - t) (by omega)).symm
    · exact hadj t (by omega)
  · intro i hi
    fin_cases i <;> simp at hi ⊢
    · have := hv.adj (j - 1) (by omega)
      rwa [show j - 1 + 1 = j by omega] at this
    · rw [show m + 1 - (m - j) = j + 1 by omega]
      exact (hv.adj j (by omega)).symm
    · rw [← heK]; exact hadj K le_rfl
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp at hi
    · rw [show j = 0 + 1 by omega]; exact hv.adj 0 (by omega)
    · rw [show j = m by omega]; exact hv.close.symm
    · subst hi; rw [← he0, ← heK]; exact hadj 0 le_rfl

/-- **A cycle and an ear give a theta.** An extra path from `v i` to `v j` (`i ≠ j`), with all
internal vertices off the cycle, and a chord (`¬ Consec`) when it has no internal vertex. -/
theorem theta_of_cyc_ear {G : SimpleGraph V} {v : ℕ → V} {m : ℕ} (hv : IsCyc G v m) {i j : ℕ}
    (hi : i ≤ m) (hj : j ≤ m) (hij : i ≠ j) {K : ℕ} {e : ℕ → V} (he0 : e 0 = v i)
    (heK : e (K + 1) = v j) (hadj : ∀ t, t ≤ K → G.Adj (e t) (e (t + 1)))
    (hinj : ∀ t s, 1 ≤ t → t ≤ K → 1 ≤ s → s ≤ K → e t = e s → t = s)
    (hout : ∀ t s, 1 ≤ t → t ≤ K → s ≤ m → e t ≠ v s)
    (hK : K = 0 → ¬ Consec m i j) : Nonempty (Theta G) := by
  have hw := hv.rot hi
  have hw0 : rot v m i 0 = v i := by unfold rot; rw [if_pos (by omega), zero_add]
  obtain ⟨j', hj'1, hj'm, hwj, hcj⟩ : ∃ j', 1 ≤ j' ∧ j' ≤ m ∧ rot v m i j' = v j ∧
      (Consec m 0 j' → Consec m i j) := by
    by_cases hle : i ≤ j
    · refine ⟨j - i, by omega, by omega, ?_, ?_⟩
      · unfold rot; rw [if_pos (by omega), show j - i + i = j by omega]
      · unfold Consec; intro hc; omega
    · refine ⟨j + (m + 1) - i, by omega, by omega, ?_, ?_⟩
      · unfold rot
        rw [if_neg (by omega), show j + (m + 1) - i + i - (m + 1) = j by omega]
      · unfold Consec; intro hc; omega
  refine theta_of_cyc_ear0 hw hj'1 hj'm (he0.trans hw0.symm) (heK.trans hwj.symm) hadj hinj
    ?_ ?_
  · intro t s ht1 ht2 hs
    obtain ⟨s', hs', he⟩ := rot_eq v hi hs
    rw [he]; exact hout t s' ht1 ht2 hs'
  · intro hK0 hc
    exact hK hK0 (hcj hc)

/-- In a theta-free graph every cycle is induced. -/
theorem IsCyc.adj_iff {G : SimpleGraph V} (hT : IsEmpty (Theta G)) {v : ℕ → V} {m : ℕ}
    (hv : IsCyc G v m) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    G.Adj (v i) (v j) ↔ Consec m i j := by
  refine ⟨fun hadj => ?_, hv.adj_of_consec hi hj⟩
  by_contra hc
  have hij : i ≠ j := by rintro rfl; exact G.irrefl hadj
  obtain ⟨T⟩ := theta_of_cyc_ear hv hi hj hij (K := 0)
    (e := fun t => if t = 0 then v i else v j) (by simp) (by simp)
    (fun t ht => by
      have : t = 0 := by omega
      subst this; simpa using hadj)
    (fun t s ht1 ht2 => by omega) (fun t s ht1 ht2 => by omega) (fun _ => hc)
  exact hT.false T

/-! ## Nonseparable sets -/

theorem exists_mem_ne_ne {B : Finset V} (h3 : 3 ≤ B.card) (a b : V) :
    ∃ c ∈ B, c ≠ a ∧ c ≠ b := by
  have h1 := Finset.pred_card_le_card_erase (s := B) (a := a)
  have h2 := Finset.pred_card_le_card_erase (s := B.erase a) (a := b)
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 < ((B.erase a).erase b).card by omega)
  obtain ⟨hcb, hc'⟩ := Finset.mem_erase.1 hc
  obtain ⟨hca, hcB⟩ := Finset.mem_erase.1 hc'
  exact ⟨c, hcB, hca, hcb⟩

/-- A nonseparable set with at least three vertices contains a cycle. -/
theorem exists_cyc_of_nonsep {G : SimpleGraph V} {B : Finset V} (hB : Nonsep G B)
    (h3 : 3 ≤ B.card) : ∃ v : ℕ → V, ∃ m, IsCyc G v m ∧ ∀ t, t ≤ m → v t ∈ B := by
  classical
  obtain ⟨u, hu⟩ := hB.1
  -- two distinct neighbours of `u` in `B`
  obtain ⟨c, hcB, hcu, -⟩ := exists_mem_ne_ne h3 u u
  obtain ⟨i, hi, w₁, hw₁, huw₁⟩ := hB.2.1 {u} (Finset.singleton_subset_iff.2 hu)
    (Finset.singleton_nonempty u) ⟨c, Finset.mem_sdiff.2 ⟨hcB, by simpa using hcu⟩⟩
  rw [Finset.mem_singleton] at hi; subst hi
  obtain ⟨hw₁B, hw₁u⟩ := Finset.mem_sdiff.1 hw₁
  rw [Finset.mem_singleton] at hw₁u
  obtain ⟨d, hdB, hdu, hdw⟩ := exists_mem_ne_ne h3 i w₁
  have hconn₁ := hB.2.2 h3 w₁ hw₁B
  obtain ⟨i', hi', w₂, hw₂, huw₂⟩ := hconn₁ {i}
    (Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨fun h => hw₁u h.symm, hu⟩))
    (Finset.singleton_nonempty i)
    ⟨d, Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hdw, hdB⟩, by simpa using hdu⟩⟩
  rw [Finset.mem_singleton] at hi'; subst hi'
  obtain ⟨hw₂E, hw₂u⟩ := Finset.mem_sdiff.1 hw₂
  rw [Finset.mem_singleton] at hw₂u
  obtain ⟨hw₂w₁, hw₂B⟩ := Finset.mem_erase.1 hw₂E
  -- a path from `w₁` to `w₂` avoiding `u`
  have hconn := hB.2.2 h3 i' hu
  obtain ⟨k, p, hp, hp0, hpk, -, hpinj⟩ := exists_path_to (T := {w₂})
    (exists_walk hconn (Finset.mem_erase.2 ⟨hw₁u, hw₁B⟩) (Finset.mem_erase.2 ⟨hw₂u, hw₂B⟩)
      |>.imp fun k ⟨p, hp, h0, hk⟩ => ⟨p, hp, h0, Finset.mem_singleton.2 hk⟩)
  rw [Finset.mem_singleton] at hpk
  have hk1 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    subst this
    exact hw₂w₁ (hpk.symm.trans hp0)
  have hpu : ∀ t, t ≤ k → p t ≠ i' ∧ p t ∈ B := fun t ht => Finset.mem_erase.1 (hp.1 t ht)
  refine ⟨fun t => if t = 0 then i' else p (t - 1), k + 1, ⟨by omega, ?_, ?_, ?_⟩, ?_⟩
  · intro a b ha hb hab
    split_ifs at hab with h1 h2 h2
    · omega
    · exact absurd hab.symm (hpu _ (by omega)).1
    · exact absurd hab (hpu _ (by omega)).1
    · have := hpinj _ _ (by omega) (by omega) hab; omega
  · intro a ha
    by_cases h0 : a = 0
    · subst h0; simp only [if_pos rfl, if_neg (show (0 : ℕ) + 1 ≠ 0 by omega)]
      rw [show 0 + 1 - 1 = 0 by omega, hp0]; exact huw₁
    · rw [if_neg h0, if_neg (by omega), show a + 1 - 1 = a - 1 + 1 by omega]
      exact hp.2 _ (by omega)
  · simp only [if_neg (show k + 1 ≠ 0 by omega), if_pos rfl, show k + 1 - 1 = k by omega, hpk]
    exact huw₂.symm
  · intro t ht
    show (if t = 0 then i' else p (t - 1)) ∈ B
    split_ifs with h0
    · exact hu
    · exact (hpu _ (by omega)).2

/-- **Theta-free nonseparable sets are induced cycles.** -/
theorem isCycleSet_of_nonsep {G : SimpleGraph V} (hT : IsEmpty (Theta G)) {B : Finset V}
    (hB : Nonsep G B) (h3 : 3 ≤ B.card) : ∃ v : ℕ → V, ∃ m, IsCycleSet G B v m := by
  classical
  obtain ⟨v, m, hv, hvB⟩ := exists_cyc_of_nonsep hB h3
  refine ⟨v, m, hv.two, hv.inj, fun q => ⟨fun hq => ?_, ?_⟩, fun i j hi hj => hv.adj_iff hT hi hj⟩
  · by_contra hqC
    push Not at hqC
    set C := (Finset.range (m + 1)).image v with hC
    have hmemC : ∀ y, y ∈ C ↔ ∃ s, s ≤ m ∧ v s = y := by
      intro y; simp [hC, Nat.lt_succ_iff]
    have hCB : C ⊆ B := by
      intro y hy; obtain ⟨s, hs, rfl⟩ := (hmemC y).1 hy; exact hvB s hs
    obtain ⟨c, hc, y, hy, hcy⟩ := hB.2.1 C hCB ⟨v 0, (hmemC _).2 ⟨0, by omega, rfl⟩⟩
      ⟨q, Finset.mem_sdiff.2 ⟨hq, fun h => by
        obtain ⟨s, hs, hsq⟩ := (hmemC q).1 h; exact hqC s hs hsq⟩⟩
    obtain ⟨i0, hi0, rfl⟩ := (hmemC c).1 hc
    obtain ⟨hyB, hyC⟩ := Finset.mem_sdiff.1 hy
    have h2 := hv.two
    obtain ⟨i1, hi1m, hi10⟩ : ∃ i1, i1 ≤ m ∧ i1 ≠ i0 := by
      by_cases h : i0 = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, fun e => h e.symm⟩
    have hne : ∀ s, s ≤ m → s ≠ i0 → v s ≠ v i0 := fun s hs h e => h (hv.inj _ _ hs hi0 e)
    have hconn := hB.2.2 h3 (v i0) (hvB i0 hi0)
    have hyE : y ∈ B.erase (v i0) :=
      Finset.mem_erase.2 ⟨fun h => hyC (h ▸ hc), hyB⟩
    have hv1E : v i1 ∈ B.erase (v i0) := Finset.mem_erase.2 ⟨hne i1 hi1m hi10, hvB i1 hi1m⟩
    obtain ⟨K, p, hp, hp0, hpK, hpT, hpinj⟩ := exists_path_to (T := C.erase (v i0))
      (exists_walk hconn hyE hv1E |>.imp fun k ⟨p, hp, h0, hk⟩ =>
        ⟨p, hp, h0, Finset.mem_erase.2 ⟨hk ▸ hne i1 hi1m hi10, (hmemC _).2 ⟨i1, hi1m, hk.symm⟩⟩⟩)
    obtain ⟨hpKc, hpKC⟩ := Finset.mem_erase.1 hpK
    obtain ⟨j, hj, hjp⟩ := (hmemC _).1 hpKC
    have hji : j ≠ i0 := by rintro rfl; exact hpKc hjp.symm
    have hK1 : 1 ≤ K := by
      by_contra h0
      have : K = 0 := by omega
      subst this
      exact hyC (hp0 ▸ hpKC)
    -- internal vertices of the ear are off the cycle
    have hoff : ∀ t, t < K → ∀ s, s ≤ m → p t ≠ v s := by
      intro t ht s hs hps
      have hpE := Finset.mem_erase.1 (hp.1 t ht.le)
      by_cases hsi : s = i0
      · subst hsi; exact hpE.1 hps
      · exact hpT t ht (Finset.mem_erase.2 ⟨hps ▸ hne s hs hsi, (hmemC _).2 ⟨s, hs, hps.symm⟩⟩)
    obtain ⟨T⟩ := theta_of_cyc_ear hv hi0 hj hji.symm (K := K)
      (e := fun t => if t = 0 then v i0 else p (t - 1)) (by simp)
      (by simp only [if_neg (show K + 1 ≠ 0 by omega), show K + 1 - 1 = K by omega]; exact hjp.symm)
      (fun t ht => by
        by_cases h0 : t = 0
        · subst h0; simp only [if_pos rfl, if_neg (show (0 : ℕ) + 1 ≠ 0 by omega),
            show 0 + 1 - 1 = 0 by omega, hp0]; exact hcy
        · simp only [if_neg h0, if_neg (show t + 1 ≠ 0 by omega),
            show t + 1 - 1 = t - 1 + 1 by omega]
          exact hp.2 _ (by omega))
      (fun t s ht1 ht2 hs1 hs2 h => by
        simp only [if_neg (show t ≠ 0 by omega), if_neg (show s ≠ 0 by omega)] at h
        have := hpinj _ _ (by omega) (by omega) h; omega)
      (fun t s ht1 ht2 hs => by
        simp only [if_neg (show t ≠ 0 by omega)]
        exact hoff _ (by omega) s hs)
      (fun h => absurd h (by omega))
    exact hT.false T
  · rintro ⟨i, hi, rfl⟩
    exact hvB i hi

end PSDPowered
