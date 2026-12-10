/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.BlockAssignment

/-!
# The blocks of a graph form a tree-like list (the bridge to §5)

Mathlib has no block–cut tree. We work with vertex sets:

* `PSDPowered.ConnSet G S`: `S` cannot be split into two nonempty parts with no edge between them
  (connectivity of `G[S]`, phrased with cuts);
* `PSDPowered.Nonsep G S`: `S` is nonempty, connected, and (when `|S| ≥ 3`) stays connected after
  deleting any vertex: `G[S]` is a single vertex, an edge, or 2-connected.

**Main theorem** (`PSDPowered.exists_blocks`): every finite simple graph has a list of
nonseparable vertex sets that is tree-like in the sense of `PSDPowered.TreeLike` (each member meets
the union of the later ones in at most one vertex), covers every vertex and every edge, and is
*maximal*: every nonseparable set with at least two vertices lies inside a member
(`PSDPowered.nonsep_subset_member`). These members are the blocks of `G` (maximal nonseparable
subgraphs), listed leaf-first. Consequently Theorem 5.2 holds verbatim for the blocks
(`PSDPowered.block_assignment_identity_blocks`).

The construction is the recursive splitting of §5: a disconnected set is split into two parts, a
connected set with a cut vertex `x` into two parts sharing `x`; the part containing a prescribed
root is listed last (`PSDPowered.Rooted`), which keeps the concatenation tree-like
(`PSDPowered.treeLike_append`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Connectivity of vertex sets -/

/-- `S` is connected in `G`: every split of `S` into two nonempty parts has an edge across. -/
def ConnSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ P ⊆ S, P.Nonempty → (S \ P).Nonempty → ∃ i ∈ P, ∃ j ∈ S \ P, G.Adj i j

/-- `S` is nonseparable: nonempty, connected, and without cut vertex. -/
def Nonsep (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ConnSet G S ∧ (3 ≤ S.card → ∀ x ∈ S, ConnSet G (S.erase x))

theorem not_connSet {G : SimpleGraph V} {S : Finset V} (h : ¬ ConnSet G S) :
    ∃ P ⊆ S, P.Nonempty ∧ (S \ P).Nonempty ∧ ∀ i ∈ P, ∀ j ∈ S \ P, ¬ G.Adj i j := by
  unfold ConnSet at h
  push Not at h
  obtain ⟨P, hP, h1, h2, h3⟩ := h
  exact ⟨P, hP, h1, h2, h3⟩

/-! ## Rooted lists and concatenation -/

theorem mem_unionOf_append {l₁ l₂ : List (Finset V)} {i : V} :
    i ∈ unionOf (l₁ ++ l₂) ↔ i ∈ unionOf l₁ ∨ i ∈ unionOf l₂ := by
  simp only [mem_unionOf, List.mem_append]
  constructor
  · rintro ⟨B, hB | hB, hi⟩
    · exact Or.inl ⟨B, hB, hi⟩
    · exact Or.inr ⟨B, hB, hi⟩
  · rintro (⟨B, hB, hi⟩ | ⟨B, hB, hi⟩)
    · exact ⟨B, Or.inl hB, hi⟩
    · exact ⟨B, Or.inr hB, hi⟩

/-- Every member containing `u` is the last member or is followed by a member containing `u`. -/
def Rooted (u : V) : List (Finset V) → Prop
  | [] => True
  | B :: l => Rooted u l ∧ (u ∈ B → l = [] ∨ u ∈ unionOf l)

theorem rooted_singleton (u : V) (B : Finset V) : Rooted u [B] := by
  simp [Rooted]

theorem rooted_append {u : V} {l₂ : List (Finset V)} (h₂ : Rooted u l₂) :
    ∀ l₁ : List (Finset V), (∀ B ∈ l₁, u ∈ B → u ∈ unionOf l₂) → Rooted u (l₁ ++ l₂)
  | [], _ => h₂
  | B :: l₁, h => by
    refine ⟨rooted_append h₂ l₁ fun C hC => h C (List.mem_cons_of_mem _ hC), fun huB => ?_⟩
    right
    exact mem_unionOf_append.2 (Or.inr (h B List.mem_cons_self huB))

/-- **Concatenation of tree-like lists sharing one vertex `u`**, the first rooted at `u`. -/
theorem treeLike_append {u : V} {l₂ : List (Finset V)} (h₂ : TreeLike l₂) :
    ∀ l₁ : List (Finset V), TreeLike l₁ → Rooted u l₁ →
      (∀ B ∈ l₁, ∀ y ∈ B, y ∈ unionOf l₂ → y = u) → TreeLike (l₁ ++ l₂)
  | [], _, _, _ => h₂
  | B :: l₁, ⟨ht, hc⟩, ⟨hr, hru⟩, hy => by
    refine ⟨treeLike_append h₂ l₁ ht hr fun C hC => hy C (List.mem_cons_of_mem _ hC), ?_⟩
    have hsub : B ∩ unionOf (l₁ ++ l₂) ⊆ B ∩ unionOf l₁ ∨
        (l₁ = [] ∧ B ∩ unionOf (l₁ ++ l₂) ⊆ {u}) := by
      by_cases hu : u ∈ B ∧ u ∈ unionOf l₂
      · rcases hru hu.1 with h | h
        · right
          refine ⟨h, fun y hy' => ?_⟩
          obtain ⟨hyB, hyU⟩ := Finset.mem_inter.1 hy'
          rw [h, List.nil_append] at hyU
          exact Finset.mem_singleton.2 (hy B List.mem_cons_self y hyB hyU)
        · left
          intro y hy'
          obtain ⟨hyB, hyU⟩ := Finset.mem_inter.1 hy'
          rcases mem_unionOf_append.1 hyU with h' | h'
          · exact Finset.mem_inter.2 ⟨hyB, h'⟩
          · have := hy B List.mem_cons_self y hyB h'
            subst this
            exact Finset.mem_inter.2 ⟨hyB, h⟩
      · left
        intro y hy'
        obtain ⟨hyB, hyU⟩ := Finset.mem_inter.1 hy'
        rcases mem_unionOf_append.1 hyU with h' | h'
        · exact Finset.mem_inter.2 ⟨hyB, h'⟩
        · have := hy B List.mem_cons_self y hyB h'
          subst this
          exact absurd ⟨hyB, h'⟩ hu
    rcases hsub with h | ⟨-, h⟩
    · exact (Finset.card_le_card h).trans hc
    · exact (Finset.card_le_card h).trans (by simp)

/-! ## Existence of the block list -/

/-- The output of the recursive splitting on a vertex set `W`, rooted at `v`. -/
def BlockList (G : SimpleGraph V) (W : Finset V) (v : V) (l : List (Finset V)) : Prop :=
  TreeLike l ∧ Rooted v l ∧ (∀ B ∈ l, B ⊆ W ∧ Nonsep G B) ∧
    (∀ i ∈ W, ∀ j ∈ W, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B) ∧ (∀ x ∈ W, ∃ B ∈ l, x ∈ B)

/-- Gluing the block lists of two parts `W₁, W₂` of `W` with `W₁ ∩ W₂ ⊆ {u}` and no edge between
`W₁ \ W₂` and `W₂ \ W₁`; the first list is rooted at `u`, the second at `v`. -/
theorem blockList_glue {G : SimpleGraph V} {W W₁ W₂ : Finset V} {u v : V}
    {l₁ l₂ : List (Finset V)} (h₁ : BlockList G W₁ u l₁) (h₂ : BlockList G W₂ v l₂)
    (hW : W = W₁ ∪ W₂) (hint : ∀ y ∈ W₁, y ∈ W₂ → y = u)
    (hedge : ∀ i ∈ W₁, ∀ j ∈ W₂, G.Adj i j → (i ∈ W₂ ∧ j ∈ W₂) ∨ (i ∈ W₁ ∧ j ∈ W₁))
    (hv : v ∈ W₁ → v ∈ W₂) :
    BlockList G W v (l₁ ++ l₂) := by
  obtain ⟨t₁, r₁, m₁, e₁, c₁⟩ := h₁
  obtain ⟨t₂, r₂, m₂, e₂, c₂⟩ := h₂
  have hU₂ : ∀ y, y ∈ unionOf l₂ → y ∈ W₂ := fun y hy => by
    obtain ⟨B, hB, hyB⟩ := mem_unionOf.1 hy
    exact (m₂ B hB).1 hyB
  refine ⟨treeLike_append t₂ l₁ t₁ r₁ fun B hB y hyB hyU => hint y ((m₁ B hB).1 hyB) (hU₂ y hyU),
    rooted_append r₂ l₁ fun B hB hvB => ?_, fun B hB => ?_, fun i hi j hj hij => ?_,
    fun x hx => ?_⟩
  · obtain ⟨C, hC, hvC⟩ := c₂ v (hv ((m₁ B hB).1 hvB))
    exact mem_unionOf.2 ⟨C, hC, hvC⟩
  · rcases List.mem_append.1 hB with hB | hB
    · exact ⟨(m₁ B hB).1.trans (hW ▸ Finset.subset_union_left), (m₁ B hB).2⟩
    · exact ⟨(m₂ B hB).1.trans (hW ▸ Finset.subset_union_right), (m₂ B hB).2⟩
  · rw [hW, Finset.mem_union] at hi hj
    have key : (i ∈ W₁ ∧ j ∈ W₁) ∨ (i ∈ W₂ ∧ j ∈ W₂) := by
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact Or.inl ⟨hi, hj⟩
      · rcases hedge i hi j hj hij with h | h
        · exact Or.inr h
        · exact Or.inl h
      · rcases hedge j hj i hi hij.symm with h | h
        · exact Or.inr ⟨h.2, h.1⟩
        · exact Or.inl ⟨h.2, h.1⟩
      · exact Or.inr ⟨hi, hj⟩
    rcases key with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · obtain ⟨B, hB, h⟩ := e₁ i hi j hj hij
      exact ⟨B, List.mem_append_left _ hB, h⟩
    · obtain ⟨B, hB, h⟩ := e₂ i hi j hj hij
      exact ⟨B, List.mem_append_right _ hB, h⟩
  · rw [hW, Finset.mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨B, hB, h⟩ := c₁ x hx
      exact ⟨B, List.mem_append_left _ hB, h⟩
    · obtain ⟨B, hB, h⟩ := c₂ x hx
      exact ⟨B, List.mem_append_right _ hB, h⟩

/-- **The recursive block splitting.** -/
theorem exists_blockList (G : SimpleGraph V) :
    ∀ (n : ℕ) (W : Finset V), W.card ≤ n → ∀ v, ∃ l, BlockList G W v l := by
  intro n
  induction n with
  | zero =>
    intro W hW v
    have : W = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hW)
    subst this
    exact ⟨[], trivial, trivial, by simp, by simp, by simp⟩
  | succ n ih =>
    intro W hW v
    by_cases hW0 : W.card ≤ n
    · exact ih W hW0 v
    have hWc : W.card = n + 1 := by omega
    by_cases hns : Nonsep G W
    · refine ⟨[W], ⟨trivial, by simp [unionOf]⟩, rooted_singleton v W, ?_, ?_, ?_⟩
      · intro B hB
        rw [List.mem_singleton] at hB
        subst hB
        exact ⟨subset_rfl, hns⟩
      · intro i hi j hj _
        exact ⟨W, List.mem_singleton_self _, hi, hj⟩
      · intro x hx
        exact ⟨W, List.mem_singleton_self _, hx⟩
    have hne : W.Nonempty := Finset.card_pos.1 (by omega)
    by_cases hconn : ConnSet G W
    · -- a cut vertex
      have : ∃ x ∈ W, ¬ ConnSet G (W.erase x) := by
        by_contra hc
        push Not at hc
        exact hns ⟨hne, hconn, fun _ => hc⟩
      obtain ⟨x, hxW, hx⟩ := this
      obtain ⟨P, hP, hPne, hQne, hPQ⟩ := not_connSet hx
      set Q := W.erase x \ P with hQdef
      -- the side containing the root goes second
      have glue : ∀ X Y : Finset V, X ⊆ W.erase x → Y ⊆ W.erase x →
          X.Nonempty → Y.Nonempty → (∀ y, y ∈ W.erase x → y ∈ X ∨ y ∈ Y) → Disjoint X Y →
          (∀ i ∈ X, ∀ j ∈ Y, ¬ G.Adj i j) → (v ∈ X → False) →
          ∃ l, BlockList G W v l := by
        intro X Y hX hY hXne hYne hXY hdisj hnadj hvX
        have hcX : (insert x X).card ≤ n := by
          have h1 : (insert x X).card ≤ X.card + 1 := Finset.card_insert_le _ _
          have h2 : X.card + Y.card ≤ (W.erase x).card := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact Finset.card_le_card (Finset.union_subset hX hY)
          have h3 : (W.erase x).card = n := by rw [Finset.card_erase_of_mem hxW]; omega
          have := hYne.card_pos
          omega
        have hcY : (insert x Y).card ≤ n := by
          have h1 : (insert x Y).card ≤ Y.card + 1 := Finset.card_insert_le _ _
          have h2 : X.card + Y.card ≤ (W.erase x).card := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact Finset.card_le_card (Finset.union_subset hX hY)
          have h3 : (W.erase x).card = n := by rw [Finset.card_erase_of_mem hxW]; omega
          have := hXne.card_pos
          omega
        obtain ⟨l₁, h₁⟩ := ih (insert x X) hcX x
        obtain ⟨l₂, h₂⟩ := ih (insert x Y) hcY v
        refine ⟨l₁ ++ l₂, blockList_glue h₁ h₂ ?_ ?_ ?_ ?_⟩
        · ext y
          simp only [Finset.mem_union, Finset.mem_insert]
          constructor
          · intro hy
            by_cases hyx : y = x
            · exact Or.inl (Or.inl hyx)
            · rcases hXY y (Finset.mem_erase.2 ⟨hyx, hy⟩) with h | h
              · exact Or.inl (Or.inr h)
              · exact Or.inr (Or.inr h)
          · rintro ((rfl | h) | (rfl | h))
            · exact hxW
            · exact (Finset.mem_erase.1 (hX h)).2
            · exact hxW
            · exact (Finset.mem_erase.1 (hY h)).2
        · intro y hy1 hy2
          simp only [Finset.mem_insert] at hy1 hy2
          rcases hy1 with h | h
          · exact h
          rcases hy2 with h' | h'
          · exact h'
          · exact absurd h' (Finset.disjoint_left.1 hdisj h)
        · intro i hi j hj hij
          simp only [Finset.mem_insert] at hi hj
          rcases hi with rfl | hi
          · left; exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert.2 hj⟩
          rcases hj with rfl | hj
          · right; exact ⟨Finset.mem_insert_of_mem hi, Finset.mem_insert_self _ _⟩
          · exact absurd hij (hnadj i hi j hj)
        · intro hv1
          simp only [Finset.mem_insert] at hv1 ⊢
          rcases hv1 with h | h
          · exact Or.inl h
          · exact absurd h hvX
      have hPQ' : ∀ y, y ∈ W.erase x → y ∈ P ∨ y ∈ Q := by
        intro y hy
        by_cases h : y ∈ P
        · exact Or.inl h
        · exact Or.inr (Finset.mem_sdiff.2 ⟨hy, h⟩)
      have hdisj : Disjoint P Q := Finset.disjoint_left.2 fun y hy hyQ =>
        (Finset.mem_sdiff.1 hyQ).2 hy
      by_cases hvP : v ∈ P
      · exact glue Q P Finset.sdiff_subset hP hQne hPne
          (fun y hy => (hPQ' y hy).symm) hdisj.symm
          (fun i hi j hj hij => hPQ j hj i hi hij.symm)
          (fun hvQ => (Finset.mem_sdiff.1 hvQ).2 hvP)
      · exact glue P Q hP Finset.sdiff_subset hPne hQne hPQ' hdisj hPQ hvP
    · -- disconnected
      obtain ⟨P, hP, hPne, hQne, hPQ⟩ := not_connSet hconn
      have glue : ∀ X Y : Finset V, X ⊆ W → Y ⊆ W → X.Nonempty → Y.Nonempty →
          (∀ y, y ∈ W → y ∈ X ∨ y ∈ Y) → Disjoint X Y → (∀ i ∈ X, ∀ j ∈ Y, ¬ G.Adj i j) →
          (v ∈ X → False) → ∃ l, BlockList G W v l := by
        intro X Y hX hY hXne hYne hXY hdisj hnadj hvX
        have h2 : X.card + Y.card ≤ W.card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset hX hY)
        have hcX : X.card ≤ n := by have := hYne.card_pos; omega
        have hcY : Y.card ≤ n := by have := hXne.card_pos; omega
        obtain ⟨l₁, h₁⟩ := ih X hcX v
        obtain ⟨l₂, h₂⟩ := ih Y hcY v
        refine ⟨l₁ ++ l₂, blockList_glue (u := v) h₁ h₂ ?_ ?_ ?_ ?_⟩
        · ext y
          simp only [Finset.mem_union]
          exact ⟨fun hy => hXY y hy, fun h => h.elim (fun h => hX h) (fun h => hY h)⟩
        · intro y hy1 hy2
          exact absurd hy2 (Finset.disjoint_left.1 hdisj hy1)
        · intro i hi j hj hij
          exact absurd hij (hnadj i hi j hj)
        · intro h; exact absurd h hvX
      have hPQ' : ∀ y, y ∈ W → y ∈ P ∨ y ∈ W \ P := by
        intro y hy
        by_cases h : y ∈ P
        · exact Or.inl h
        · exact Or.inr (Finset.mem_sdiff.2 ⟨hy, h⟩)
      have hdisj : Disjoint P (W \ P) := Finset.disjoint_sdiff
      by_cases hvP : v ∈ P
      · exact glue (W \ P) P Finset.sdiff_subset hP hQne hPne
          (fun y hy => (hPQ' y hy).symm) hdisj.symm
          (fun i hi j hj hij => hPQ j hj i hi hij.symm)
          (fun hvQ => (Finset.mem_sdiff.1 hvQ).2 hvP)
      · exact glue P (W \ P) hP Finset.sdiff_subset hPne hQne hPQ' hdisj hPQ hvP

/-! ## Maximality -/

/-- In a tree-like list covering the edges inside `S`, a nonseparable set `S` with at least two
vertices, contained in the union, lies inside a single member. -/
theorem nonsep_subset_member {G : SimpleGraph V} :
    ∀ (l : List (Finset V)), TreeLike l → ∀ S : Finset V, Nonsep G S → 2 ≤ S.card →
      S ⊆ unionOf l → (∀ i ∈ S, ∀ j ∈ S, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B) →
      ∃ B ∈ l, S ⊆ B
  | [], _, S, _, h2, hS, _ => by
    exfalso
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    obtain ⟨B, hB, -⟩ := mem_unionOf.1 (hS hi)
    simp at hB
  | B :: l, ⟨ht, hc⟩, S, hns, h2, hS, hcov => by
    by_cases hSB : S ⊆ B
    · exact ⟨B, List.mem_cons_self, hSB⟩
    -- `B` meets the rest in at most one vertex
    have hone : ∀ y z, y ∈ B → y ∈ unionOf l → z ∈ B → z ∈ unionOf l → y = z := fun y z hy hy' hz
      hz' => Finset.card_le_one.1 hc y (Finset.mem_inter.2 ⟨hy, hy'⟩) z
        (Finset.mem_inter.2 ⟨hz, hz'⟩)
    -- no edge of `S` joins `B \ ⋃ l` to the outside of `B`
    have hnoedge : ∀ i ∈ S, ∀ j ∈ S, i ∈ B → i ∉ unionOf l → j ∉ B → ¬ G.Adj i j := by
      intro i hi j hj hiB hiU hjB hij
      obtain ⟨C, hC, hiC, hjC⟩ := hcov i hi j hj hij
      rcases List.mem_cons.1 hC with rfl | hC
      · exact hjB hjC
      · exact hiU (mem_unionOf.2 ⟨C, hC, hiC⟩)
    by_cases hmeet : ∃ i ∈ S, i ∈ B ∧ i ∉ unionOf l
    · exfalso
      obtain ⟨i, hiS, hiB, hiU⟩ := hmeet
      obtain ⟨j, hjS, hjB⟩ := Finset.not_subset.1 hSB
      -- the possible shared vertex
      by_cases hc' : ∃ c ∈ S, c ∈ B ∧ c ∈ unionOf l
      · obtain ⟨c, hcS, hcB, hcU⟩ := hc'
        have hci : c ≠ i := fun h => hiU (h ▸ hcU)
        have hcj : c ≠ j := fun h => hjB (h ▸ hcB)
        have h3 : 3 ≤ S.card := by
          have : ({i, j, c} : Finset V) ⊆ S := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> assumption
          have hij : i ≠ j := fun h => hjB (h ▸ hiB)
          have := Finset.card_le_card this
          rw [Finset.card_insert_of_notMem (by simp [hij, Ne.symm hci]),
            Finset.card_pair (Ne.symm hcj)] at this
          exact this
        have hconn := hns.2.2 h3 c hcS
        obtain ⟨p, hp, q, hq, hpq⟩ := hconn ((S.erase c).filter (fun y => y ∈ B))
          (Finset.filter_subset _ _) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨Ne.symm hci, hiS⟩, hiB⟩⟩
          ⟨j, Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨Ne.symm hcj, hjS⟩,
            fun h => hjB (Finset.mem_filter.1 h).2⟩⟩
        obtain ⟨hpE, hpB⟩ := Finset.mem_filter.1 hp
        obtain ⟨hqE, hqB⟩ := Finset.mem_sdiff.1 hq
        have hqB' : q ∉ B := fun h => hqB (Finset.mem_filter.2 ⟨hqE, h⟩)
        have hpU : p ∉ unionOf l := fun h =>
          (Finset.mem_erase.1 hpE).1 (hone p c hpB h hcB hcU)
        exact hnoedge p (Finset.mem_erase.1 hpE).2 q (Finset.mem_erase.1 hqE).2 hpB hpU hqB' hpq
      · push Not at hc'
        obtain ⟨p, hp, q, hq, hpq⟩ := hns.2.1 (S.filter (fun y => y ∈ B)) (Finset.filter_subset _ _)
          ⟨i, Finset.mem_filter.2 ⟨hiS, hiB⟩⟩
          ⟨j, Finset.mem_sdiff.2 ⟨hjS, fun h => hjB (Finset.mem_filter.1 h).2⟩⟩
        obtain ⟨hpS, hpB⟩ := Finset.mem_filter.1 hp
        obtain ⟨hqS, hqB⟩ := Finset.mem_sdiff.1 hq
        exact hnoedge p hpS q hqS hpB (hc' p hpS hpB) (fun h => hqB (Finset.mem_filter.2 ⟨hqS, h⟩))
          hpq
    · push Not at hmeet
      have hSl : S ⊆ unionOf l := by
        intro y hy
        by_cases hyB : y ∈ B
        · exact hmeet y hy hyB
        · obtain ⟨C, hC, hyC⟩ := mem_unionOf.1 (hS hy)
          rcases List.mem_cons.1 hC with rfl | hC
          · exact absurd hyC hyB
          · exact mem_unionOf.2 ⟨C, hC, hyC⟩
      have hcov' : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → ∃ C ∈ l, i ∈ C ∧ j ∈ C := by
        intro i hi j hj hij
        obtain ⟨C, hC, hiC, hjC⟩ := hcov i hi j hj hij
        rcases List.mem_cons.1 hC with rfl | hC
        · exact absurd (hone i j hiC (hmeet i hi hiC) hjC (hmeet j hj hjC)) (G.ne_of_adj hij)
        · exact ⟨C, hC, hiC, hjC⟩
      obtain ⟨C, hC, hSC⟩ := nonsep_subset_member l ht S hns h2 hSl hcov'
      exact ⟨C, List.mem_cons_of_mem _ hC, hSC⟩

/-- **The blocks of `G` are tree-like.** There is a tree-like list of nonseparable vertex sets
covering every vertex and every edge of `G`; every nonseparable set with at least two vertices
lies in one of them, so the members with at least two vertices are exactly the maximal
nonseparable sets (the blocks). -/
theorem exists_blocks (G : SimpleGraph V) :
    ∃ l : List (Finset V), TreeLike l ∧ (∀ B ∈ l, Nonsep G B) ∧
      (∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B) ∧ (∀ x, ∃ B ∈ l, x ∈ B) ∧
      ∀ S : Finset V, Nonsep G S → 2 ≤ S.card → ∃ B ∈ l, S ⊆ B := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · refine ⟨[], trivial, by simp, fun i => isEmptyElim i, fun x => isEmptyElim x,
      fun S _ h2 => ?_⟩
    exfalso
    have : S = ∅ := Finset.eq_empty_of_isEmpty S
    simp [this] at h2
  · obtain ⟨l, ht, -, hm, he, hc⟩ :=
      exists_blockList G Finset.univ.card Finset.univ le_rfl v
    refine ⟨l, ht, fun B hB => (hm B hB).2,
      fun i j h => he i (Finset.mem_univ _) j (Finset.mem_univ _) h,
      fun x => hc x (Finset.mem_univ _), fun S hS h2 => ?_⟩
    exact nonsep_subset_member l ht S hS h2
      (fun y _ => mem_unionOf.2 (hc y (Finset.mem_univ _)))
      (fun i _ j _ h => he i (Finset.mem_univ _) j (Finset.mem_univ _) h)

/-- **Theorem 5.2 for the blocks of `G`.** For `r ≥ 2`, `H_r(G) = conv U_r(G)` where `U_r` is
built from the blocks of `G` (`PSDPowered.exists_blocks`). -/
theorem block_assignment_identity_blocks (G : SimpleGraph V) {r : ℝ} (hr : 2 ≤ r) :
    ∃ l : List (Finset V), TreeLike l ∧ (∀ B ∈ l, Nonsep G B) ∧
      (∀ S : Finset V, Nonsep G S → 2 ≤ S.card → ∃ B ∈ l, S ⊆ B) ∧
      powerHull G r = convexHull ℝ (assignmentImage G r l) := by
  obtain ⟨l, ht, hns, he, -, hmax⟩ := exists_blocks G
  exact ⟨l, ht, hns, hmax, block_assignment_identity G hr l ht he⟩

end PSDPowered
