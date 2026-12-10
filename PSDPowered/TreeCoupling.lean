/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.BlockAssignment

/-!
# The tree coupling of local state distributions (Paper III, proof of Theorem 6.1)

The paper joins local distributions of block states along the block-vertex incidence forest by
the acyclic consistency principle of Vorob'ev. Here the coupling is written without
probability: a *state* of a block `B` is a pair `(y, 1_S)` with `S ⊆ B` and `y` in the local
squared image of `G[S]`; an averaged state is a point of the convex hull of the states.

* `PSDPowered.glue_two`: two convex hulls of `{0,1}`-valued (under a linear functional `φ`)
  point sets glue to the convex hull of the compatible sums when `φ x + φ z ≤ 1` (the coupling of
  two distributions whose events "`φ = 1`" have total probability at most one).
* `PSDPowered.joint`: the joint states of a list of blocks (states with pairwise disjoint
  occupied sets), and `PSDPowered.fst_joint_subset`: their edge parts lie in `U₂(G)`.
* `PSDPowered.tree_coupling`: along a tree-like list, averaged block states whose occupancies
  sum to at most one at every vertex add up to an averaged joint state.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Pointwise

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

/-! ## Gluing two distributions -/

section Abstract

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A convex combination in which only the points with nonzero weight need to lie in `s`. -/
theorem convex_sum_mem_of_ne {ι : Type*} [Fintype ι] {s : Set E} (hs : Convex ℝ s)
    {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {p : ι → E}
    (hp : ∀ i, w i ≠ 0 → p i ∈ s) : ∑ i, w i • p i ∈ s := by
  classical
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => w i ≠ 0), w i = 1 := by
    rw [Finset.sum_filter_ne_zero]; exact hw1
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => w i ≠ 0), w i • p i = ∑ i, w i • p i := by
    rw [Finset.sum_filter_of_ne]
    intro i _ h hw
    exact h (by simp [hw])
  rw [← h2]
  exact hs.sum_mem (fun i _ => hw0 i) h1 (fun i hi => hp i (Finset.mem_filter.1 hi).2)

/-- A linear functional constant on `A` is constant on its convex hull. -/
theorem eq_on_convexHull (φ : E →ₗ[ℝ] ℝ) {A : Set E} {c : ℝ} (h : ∀ a ∈ A, φ a = c) {x : E}
    (hx : x ∈ convexHull ℝ A) : φ x = c := by
  have hsub : convexHull ℝ A ⊆ {y | φ y = c} := by
    refine convexHull_min h ?_
    intro y hy z hz a b _ _ hab
    simp only [Set.mem_setOf_eq] at hy hz ⊢
    rw [map_add, map_smul, map_smul, hy, hz, smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul]
  exact hsub hx

/-- Splitting an averaged state according to the value (`0` or `1`) of `φ`. -/
theorem decomp_zero_one (φ : E →ₗ[ℝ] ℝ) {A : Set E} (hA : ∀ a ∈ A, φ a = 0 ∨ φ a = 1) {x : E}
    (hx : x ∈ convexHull ℝ A) :
    ∃ x₁ x₀ : E, x = φ x • x₁ + (1 - φ x) • x₀ ∧ 0 ≤ φ x ∧ φ x ≤ 1 ∧
      (φ x ≠ 0 → x₁ ∈ convexHull ℝ {a | a ∈ A ∧ φ a = 1}) ∧
      (φ x ≠ 1 → x₀ ∈ convexHull ℝ {a | a ∈ A ∧ φ a = 0}) := by
  set A₁ := {a | a ∈ A ∧ φ a = 1}
  set A₀ := {a | a ∈ A ∧ φ a = 0}
  have hU : A = A₁ ∪ A₀ := by
    ext a
    simp only [A₁, A₀, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro ha; rcases hA a ha with h | h
      · exact Or.inr ⟨ha, h⟩
      · exact Or.inl ⟨ha, h⟩
    · rintro (⟨ha, -⟩ | ⟨ha, -⟩) <;> exact ha
  rcases Set.eq_empty_or_nonempty A₁ with h1 | h1
  · have hx0 : x ∈ convexHull ℝ A₀ := by rw [hU, h1, Set.empty_union] at hx; exact hx
    have hφ : φ x = 0 := eq_on_convexHull φ (fun a ha => ha.2) hx0
    refine ⟨x, x, by rw [hφ]; simp, by rw [hφ], by rw [hφ]; norm_num, fun h => absurd hφ h,
      fun _ => hx0⟩
  rcases Set.eq_empty_or_nonempty A₀ with h0 | h0
  · have hx1 : x ∈ convexHull ℝ A₁ := by rw [hU, h0, Set.union_empty] at hx; exact hx
    have hφ : φ x = 1 := eq_on_convexHull φ (fun a ha => ha.2) hx1
    refine ⟨x, x, by rw [hφ]; simp, by rw [hφ]; norm_num, by rw [hφ], fun _ => hx1,
      fun h => absurd hφ h⟩
  rw [hU, convexHull_union h1 h0, mem_convexJoin] at hx
  obtain ⟨a, ha, b, hb, α, β, hα, hβ, hαβ, rfl⟩ := hx
  have hφa : φ a = 1 := eq_on_convexHull φ (fun y hy => hy.2) ha
  have hφb : φ b = 0 := eq_on_convexHull φ (fun y hy => hy.2) hb
  have hφx : φ (α • a + β • b) = α := by
    rw [map_add, map_smul, map_smul, hφa, hφb, smul_eq_mul, smul_eq_mul]; ring
  rw [hφx]
  refine ⟨a, b, by rw [show 1 - α = β by linarith], hα, by linarith, fun _ => ha, fun _ => hb⟩

/-- **Gluing two averaged states** whose `φ`-events have total mass at most one. -/
theorem glue_two (φ : E →ₗ[ℝ] ℝ) {A C : Set E} (hA : ∀ a ∈ A, φ a = 0 ∨ φ a = 1)
    (hC : ∀ c ∈ C, φ c = 0 ∨ φ c = 1) {x z : E} (hx : x ∈ convexHull ℝ A)
    (hz : z ∈ convexHull ℝ C) (h : φ x + φ z ≤ 1) :
    x + z ∈ convexHull ℝ {y | ∃ a ∈ A, ∃ c ∈ C, φ a + φ c ≤ 1 ∧ y = a + c} := by
  set T := {y | ∃ a ∈ A, ∃ c ∈ C, φ a + φ c ≤ 1 ∧ y = a + c}
  obtain ⟨x₁, x₀, hxe, hθ0, hθ1, hx₁, hx₀⟩ := decomp_zero_one φ hA hx
  obtain ⟨z₁, z₀, hze, hη0, hη1, hz₁, hz₀⟩ := decomp_zero_one φ hC hz
  set θ := φ x
  set η := φ z
  have key : ∀ (i j : ℝ), i + j ≤ 1 → ∀ a' c', a' ∈ convexHull ℝ {a | a ∈ A ∧ φ a = i} →
      c' ∈ convexHull ℝ {c | c ∈ C ∧ φ c = j} → a' + c' ∈ convexHull ℝ T := by
    intro i j hij a' c' ha' hc'
    have hsub : {a | a ∈ A ∧ φ a = i} + {c | c ∈ C ∧ φ c = j} ⊆ T := by
      rintro _ ⟨a, ⟨ha, hai⟩, c, ⟨hc, hcj⟩, rfl⟩
      exact ⟨a, ha, c, hc, by rw [hai, hcj]; exact hij, rfl⟩
    have := Set.add_mem_add ha' hc'
    rw [← convexHull_add] at this
    exact convexHull_mono hsub this
  have heq : x + z = ∑ i : Fin 3, (![θ, η, 1 - θ - η] i) • (![x₁ + z₀, x₀ + z₁, x₀ + z₀] i) := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hxe, hze]
    module
  rw [heq]
  refine convex_sum_mem_of_ne (convex_convexHull ℝ T) (fun i => ?_) ?_ (fun i hi => ?_)
  · fin_cases i <;> simp <;> linarith
  · rw [Fin.sum_univ_three]; simp; try ring
  · fin_cases i <;> simp at hi ⊢
    · exact key 1 0 (by norm_num) _ _ (hx₁ hi) (hz₀ (by intro h1; apply hi; linarith))
    · exact key 0 1 (by norm_num) _ _ (hx₀ (by intro h1; apply hi; linarith)) (hz₁ hi)
    · exact key 0 0 (by norm_num) _ _ (hx₀ (by intro h1; apply hi; linarith))
        (hz₀ (by intro h1; apply hi; linarith))

end Abstract

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Block states and joint states -/

/-- Edge vectors together with vertex occupancy vectors. -/
abbrev StateSpace (G : SimpleGraph V) := (G.edgeSet → ℝ) × (V → ℝ)

/-- The indicator vector of a vertex set. -/
def ind (S : Finset V) : V → ℝ := fun v => if v ∈ S then 1 else 0

theorem ind_cases (S : Finset V) (v : V) : ind S v = 0 ∨ ind S v = 1 := by
  unfold ind; split_ifs <;> simp

/-- The states of a block `B`: a local squared image on a selected set `S ⊆ B`, with the
occupancy vector `1_S`. -/
def states (G : SimpleGraph V) (B : Finset V) : Set (StateSpace G) :=
  {s | ∃ S ⊆ B, s.1 ∈ localImage G 2 S ∧ s.2 = ind S}

/-- The joint states of a list of blocks: sums of block states with disjoint occupied sets. -/
def joint (G : SimpleGraph V) : List (Finset V) → Set (StateSpace G)
  | [] => {0}
  | B :: l => {w | ∃ s ∈ states G B, ∃ t ∈ joint G l, (∀ v, s.2 v + t.2 v ≤ 1) ∧ w = s + t}

theorem joint_spec (G : SimpleGraph V) : ∀ (l : List (Finset V)) (t : StateSpace G),
    t ∈ joint G l → (∀ v, t.2 v = 0 ∨ t.2 v = 1) ∧ (∀ v, t.2 v ≠ 0 → v ∈ unionOf l) ∧
      ∃ S : Fin l.length → Finset V, (∀ k, S k ⊆ blk l k) ∧
        (∀ k k', k ≠ k' → Disjoint (S k) (S k')) ∧ (∀ k, ∀ v ∈ S k, t.2 v = 1) ∧
        ∃ y : Fin l.length → G.edgeSet → ℝ, (∀ k, y k ∈ localImage G 2 (S k)) ∧ t.1 = ∑ k, y k
  | [], t, ht => by
    simp only [joint, Set.mem_singleton_iff] at ht
    subst ht
    refine ⟨fun v => Or.inl rfl, fun v h => absurd rfl h, Fin.elim0, fun k => k.elim0,
      fun k => k.elim0, fun k => k.elim0, Fin.elim0, fun k => k.elim0, ?_⟩
    simp
  | B :: l, t, ht => by
    obtain ⟨s, ⟨SB, hSB, hy, hs2⟩, u, hu, hle, rfl⟩ := ht
    obtain ⟨hu01, husupp, S, hSl, hdisj, hocc, y, hyl, hu1⟩ := joint_spec G l u hu
    have hle' : ∀ v, ind SB v + u.2 v ≤ 1 := fun v => hs2 ▸ hle v
    have hval : ∀ v, (s + u).2 v = ind SB v + u.2 v := fun v => by
      simp only [Prod.snd_add, Pi.add_apply, hs2]
    -- occupied vertices of the head are free in the tail and conversely
    have hfree1 : ∀ v ∈ SB, u.2 v = 0 := by
      intro v hv
      have h1 : ind SB v = 1 := by simp [ind, hv]
      have := hle' v
      rcases hu01 v with h | h
      · exact h
      · rw [h1, h] at this; norm_num at this
    have hfree2 : ∀ k, ∀ v ∈ S k, v ∉ SB := by
      intro k v hv hvB
      have := hfree1 v hvB
      rw [hocc k v hv] at this; norm_num at this
    refine ⟨fun v => ?_, fun v hv => ?_, Fin.cons SB S, fun k => ?_, fun k k' hkk' => ?_,
      fun k v hv => ?_, Fin.cons s.1 y, fun k => ?_, ?_⟩
    · rw [hval]
      have := hle' v
      rcases ind_cases SB v with h | h <;> rcases hu01 v with h' | h' <;> rw [h, h'] at this ⊢ <;>
        first | (left; norm_num; done) | (right; norm_num; done) | (exfalso; linarith)
    · rw [hval] at hv
      rw [mem_unionOf]
      by_cases hvS : v ∈ SB
      · exact ⟨B, List.mem_cons_self, hSB hvS⟩
      · have h0 : ind SB v = 0 := by simp [ind, hvS]
        rw [h0, zero_add] at hv
        obtain ⟨C, hC, hvC⟩ := mem_unionOf.1 (husupp v hv)
        exact ⟨C, List.mem_cons_of_mem _ hC, hvC⟩
    · refine Fin.cases ?_ (fun k => ?_) k
      · simpa using hSB
      · simpa using hSl k
    · induction k using Fin.cases with
      | zero =>
        induction k' using Fin.cases with
        | zero => exact absurd rfl hkk'
        | succ k' =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact Finset.disjoint_left.2 fun v hv hv' => hfree2 k' v hv' hv
      | succ k =>
        induction k' using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact Finset.disjoint_left.2 fun v hv hv' => hfree2 k v hv hv'
        | succ k' =>
          simp only [Fin.cons_succ]
          exact hdisj k k' fun h => hkk' (h ▸ rfl)
    · rw [hval]
      induction k using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero] at hv
        rw [hfree1 v hv]; simp [ind, hv]
      | succ k =>
        simp only [Fin.cons_succ] at hv
        rw [hocc k v hv]; simp [ind, hfree2 k v hv]
    · induction k using Fin.cases with
      | zero => simpa using hy
      | succ k => simpa using hyl k
    · rw [Prod.fst_add, hu1]
      exact (Fin.sum_cons s.1 y).symm

/-- The edge parts of joint states lie in `U₂(G)`. -/
theorem fst_joint_subset (G : SimpleGraph V) (l : List (Finset V)) :
    Prod.fst '' joint G l ⊆ assignmentImage G 2 l := by
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨-, -, S, hS, hdisj, -, y, hy, he⟩ := joint_spec G l t ht
  exact ⟨S, hS, hdisj, y, hy, he⟩

/-! ## The tree coupling -/

theorem states_cases {G : SimpleGraph V} {B : Finset V} {s : StateSpace G} (hs : s ∈ states G B)
    (v : V) : s.2 v = 0 ∨ s.2 v = 1 := by
  obtain ⟨S, -, -, h⟩ := hs
  rw [h]; exact ind_cases S v

theorem states_supp {G : SimpleGraph V} {B : Finset V} {s : StateSpace G} (hs : s ∈ states G B)
    {v : V} (hv : s.2 v ≠ 0) : v ∈ B := by
  obtain ⟨S, hSB, -, h⟩ := hs
  rw [h] at hv
  by_contra hvB
  exact hv (by simp [ind, show v ∉ S from fun h => hvB (hSB h)])

/-- The occupancy part of an averaged state is nonnegative. -/
theorem occ_nonneg {G : SimpleGraph V} {A : Set (StateSpace G)}
    (hA : ∀ a ∈ A, ∀ v, a.2 v = 0 ∨ a.2 v = 1) {z : StateSpace G} (hz : z ∈ convexHull ℝ A)
    (v : V) : 0 ≤ z.2 v := by
  have hsub : convexHull ℝ A ⊆ {y : StateSpace G | 0 ≤ y.2 v} := by
    refine convexHull_min (fun a ha => ?_) ?_
    · rcases hA a ha v with h | h <;> simp [h]
    · intro y hy w hw a b ha hb _
      simp only [Set.mem_setOf_eq, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at hy hw ⊢
      positivity
  exact hsub hz

/-- The functional `s ↦ ∑_{u ∈ U} s.2 u`. -/
def occOn (G : SimpleGraph V) (U : Finset V) : StateSpace G →ₗ[ℝ] ℝ where
  toFun s := ∑ u ∈ U, s.2 u
  map_add' s t := by simp [Finset.sum_add_distrib]
  map_smul' c s := by simp [Finset.mul_sum]

/-- **Tree coupling.** Along a tree-like list, averaged block states whose occupancies sum to at
most one at every vertex add up to an averaged joint state. -/
theorem tree_coupling (G : SimpleGraph V) : ∀ (l : List (Finset V)), TreeLike l →
    ∀ z : Fin l.length → StateSpace G,
      (∀ k : Fin l.length, z k ∈ convexHull ℝ (states G (blk l k))) →
      (∀ v, ∑ k, (z k).2 v ≤ 1) → ∑ k, z k ∈ convexHull ℝ (joint G l)
  | [], _, z, _, _ => by
    rw [show ∑ k, z k = 0 from Finset.sum_eq_zero fun k _ => Fin.elim0 k]
    exact subset_convexHull ℝ _ (by simp [joint])
  | B :: l, ⟨htl, hcard⟩, z, hz, hocc => by
    have hsum : ∑ k, z k = z 0 + ∑ k : Fin l.length, z k.succ := Fin.sum_univ_succ z
    have hz0 : z 0 ∈ convexHull ℝ (states G B) := by simpa using hz 0
    have hzs : ∀ k : Fin l.length, z k.succ ∈ convexHull ℝ (states G (blk l k)) := by
      intro k; simpa using hz k.succ
    have hnn : ∀ k v, 0 ≤ (z k).2 v := fun k v =>
      occ_nonneg (fun a ha => states_cases ha) (hz k) v
    have hoccv : ∀ v, (z 0).2 v + ∑ k : Fin l.length, (z k.succ).2 v ≤ 1 := by
      intro v
      have := hocc v
      rwa [show ∑ k, (z k).2 v = (z 0).2 v + ∑ k : Fin l.length, (z k.succ).2 v from
        Fin.sum_univ_succ (fun k => (z k).2 v)] at this
    have hIH := tree_coupling G l htl (fun k => z k.succ) hzs (fun v => by
      have := hoccv v; have := hnn 0 v; linarith)
    rw [hsum]
    set U := B ∩ unionOf l
    set φ := occOn G U
    have hφapp : ∀ s : StateSpace G, φ s = ∑ u ∈ U, s.2 u := fun s => rfl
    -- `U` has at most one vertex
    have hU : U = ∅ ∨ ∃ u, U = {u} := by
      rcases Finset.eq_empty_or_nonempty U with h | ⟨u, hu⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, Finset.eq_singleton_iff_unique_mem.2
          ⟨hu, fun w hw => Finset.card_le_one.1 hcard w hw u hu⟩⟩
    have hφ01 : ∀ s : StateSpace G, (∀ v, s.2 v = 0 ∨ s.2 v = 1) → φ s = 0 ∨ φ s = 1 := by
      intro s hs
      rw [hφapp]
      rcases hU with h | ⟨u, h⟩
      · rw [h]; simp
      · rw [h, Finset.sum_singleton]; exact hs u
    have hjoint01 : ∀ t ∈ joint G l, ∀ v, t.2 v = 0 ∨ t.2 v = 1 := fun t ht =>
      (joint_spec G l t ht).1
    have hglue := glue_two φ (A := states G B) (C := joint G l)
      (fun a ha => hφ01 a (states_cases ha)) (fun c hc => hφ01 c (hjoint01 c hc)) hz0 hIH
      (by
        rw [hφapp, hφapp]
        rcases hU with h | ⟨u, h⟩
        · rw [h]; simp
        · rw [h, Finset.sum_singleton, Finset.sum_singleton]
          have := hoccv u
          simpa [Prod.snd_sum, Finset.sum_apply] using this)
    refine convexHull_mono ?_ hglue
    rintro _ ⟨a, ha, c, hc, hac, rfl⟩
    refine ⟨a, ha, c, hc, fun v => ?_, rfl⟩
    rcases states_cases ha v with h | h
    · rw [h, zero_add]
      rcases hjoint01 c hc v with h' | h' <;> rw [h'] <;> norm_num
    · rcases hjoint01 c hc v with h' | h'
      · rw [h, h']; norm_num
      · exfalso
        have hvU : v ∈ U := Finset.mem_inter.2 ⟨states_supp ha (by rw [h]; norm_num),
          (joint_spec G l c hc).2.1 v (by rw [h']; norm_num)⟩
        rcases hU with hU' | ⟨u, hU'⟩
        · rw [hU'] at hvU; simp at hvU
        · rw [hU', Finset.mem_singleton] at hvU
          subst hvU
          rw [hφapp, hφapp, hU', Finset.sum_singleton, Finset.sum_singleton, h, h'] at hac
          norm_num at hac

end PSDPowered
