/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPoweredSpec
public import PSDPowered.Polyhedrality
public import PSDPowered.Theorem41
public import PSDPowered.Blocks
public import PSDPowered.Theorem61
public import PSDPowered.Corollary62
public import PSDPowered.Identity81
public import PSDPowered.TriangleTwo
public import PSDPowered.TrianglePower
public import PSDPowered.Reduction
public import PSDPowered.ReductionSup
public import PSDPowered.Gadget73
public import PSDPowered.TwoPrism
public import PSDPowered.Sound73

/-!
# Powered images of sparse positive semidefinite cones: Solution

Proofs of the statements of `PSDPoweredChallenge`. The definitions come from `PSDPoweredSpec`
(identical to those of the Challenge); the proofs are thin wrappers over the library
`PSDPowered`, whose definitions have the same bodies (bridged by `rfl`, by an induction for
`TreeLike`, by structure equivalences for `Theta` and `CactusCover`, and by unfolding the
incidence vectors of Edmonds' `MatchingPolytope.matchingVectors`).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false

/-! ## Bridges to the library `PSDPowered` -/

namespace PSDPoweredImages

section Bridges

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem treeLike_iff (l : List (Finset V)) : TreeLike l ↔ PSDPowered.TreeLike l := by
  induction l with
  | nil => exact Iff.rfl
  | cons B l ih =>
    show TreeLike l ∧ _ ↔ PSDPowered.TreeLike l ∧ _
    rw [ih]
    rfl

theorem matchingVectors_eq (H : SimpleGraph V) [DecidableRel H.Adj] :
    matchingVectors H = MatchingPolytope.matchingVectors H := by
  classical
  ext x
  refine exists_congr fun M => and_congr_right fun _ => ?_
  have h : (fun e : H.edgeSet => if (e : Sym2 V) ∈ M.edgeSet then (1 : ℝ) else 0) =
      MatchingPolytope.incidence H M := by
    funext e
    unfold MatchingPolytope.incidence
    split_ifs <;> rfl
  exact h ▸ Iff.rfl

/-- Theta subgraphs of the Challenge and of the library correspond. -/
def thetaEquiv (G : SimpleGraph V) : Theta G ≃ PSDPowered.Theta G where
  toFun T := ⟨T.a, T.b, T.k, T.p, T.hab, T.hdir, T.hinj, T.hpa, T.hpb, T.adj_a, T.adj_p,
    T.adj_b, T.adj_ab⟩
  invFun T := ⟨T.a, T.b, T.k, T.p, T.hab, T.hdir, T.hinj, T.hpa, T.hpb, T.adj_a, T.adj_p,
    T.adj_b, T.adj_ab⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cactus covers of the Challenge and of the library correspond. -/
def cactusEquiv (G : SimpleGraph V) : CactusCover G ≃ PSDPowered.CactusCover G where
  toFun C := ⟨C.l, (treeLike_iff C.l).1 C.treeLike, C.cover, C.seq, C.len, C.piece⟩
  invFun C := ⟨C.l, (treeLike_iff C.l).2 C.treeLike, C.cover, C.seq, C.len, C.piece⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem isCactus_iff (G : SimpleGraph V) : IsCactus G ↔ PSDPowered.IsCactus G :=
  ⟨fun ⟨C⟩ => ⟨cactusEquiv G C⟩, fun ⟨C⟩ => ⟨(cactusEquiv G).symm C⟩⟩

theorem mem_matchingHull_iff (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (p : G.edgeSet → ℝ) :
    toBlock G B p ∈ convexHull ℝ (matchingVectors (blockGraph G B)) ↔
      PSDPowered.toBlock G B p ∈
        convexHull ℝ (MatchingPolytope.matchingVectors (PSDPowered.blockGraph G B)) := by
  classical
  rw [matchingVectors_eq (blockGraph G B)]
  exact Iff.rfl

theorem system61_iff (G : SimpleGraph V) [DecidableRel G.Adj] (l : List (Finset V))
    (x : G.edgeSet → ℝ) : System61 G l x ↔ PSDPowered.System61 G l x := by
  constructor
  · rintro ⟨p, lam, W, hp, hM, hT, hv, hx⟩
    exact ⟨p, lam, W, hp, fun k hk => (mem_matchingHull_iff G _ p).1 (hM k hk), hT, hv, hx⟩
  · rintro ⟨p, lam, W, hp, hM, hT, hv, hx⟩
    exact ⟨p, lam, W, hp, fun k hk => (mem_matchingHull_iff G _ p).2 (hM k hk), hT, hv, hx⟩

end Bridges

/-! ## The statements -/

section Graphs

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem isPolytope_powerHull_iff (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℝ} (hr : 0 < r) :
    IsPolytope (powerHull G r) ↔
      if 2 ≤ r then (∀ i j k, G.Adj i j → G.Adj j k → ¬ G.Adj k i)
      else ∀ v, G.degree v ≤ 1 :=
  PSDPowered.isPolytope_powerHull_iff G hr

theorem isPolytope_powerHull_iff_eq_matchingHull (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℝ} (hr : 0 < r) :
    IsPolytope (powerHull G r) ↔ powerHull G r = convexHull ℝ (matchingVectors G) := by
  rw [matchingVectors_eq, MatchingPolytope.edmonds_matching_polytope]
  exact PSDPowered.isPolytope_powerHull_iff_eq_matchingPolytope G hr

theorem theorem_4_1 (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ r : ℝ, 0 < r → r < 1 → (Convex ℝ (powerImage G r) ↔ G.IsAcyclic)) ∧
    (Convex ℝ (powerImage G 1) ↔ IsEmpty (Theta G)) ∧
    (Nonempty V → (Convex ℝ (powerImage G 1) ↔ IsCactus G)) ∧
    (∀ r : ℝ, 1 < r → r ≤ 2 → (Convex ℝ (powerImage G r) ↔ StarsAndTriangles G)) ∧
    (∀ r : ℝ, 2 < r → (Convex ℝ (powerImage G r) ↔ ∀ v, G.degree v ≤ 1)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := PSDPowered.theorem_4_1 G
  refine ⟨h1, ?_, fun hV => ?_, h4, h5⟩
  · rw [(thetaEquiv G).isEmpty_congr]
    exact h2
  · rw [isCactus_iff]
    exact h3 hV

theorem block_assignment_identity_blocks (G : SimpleGraph V) {r : ℝ} (hr : 2 ≤ r) :
    ∃ l : List (Finset V), TreeLike l ∧ (∀ B ∈ l, Nonsep G B) ∧
      (∀ S : Finset V, Nonsep G S → 2 ≤ S.card → ∃ B ∈ l, S ⊆ B) ∧
      powerHull G r = convexHull ℝ (assignmentImage G r l) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := PSDPowered.block_assignment_identity_blocks G hr
  exact ⟨l, (treeLike_iff l).2 h1, h2, h3, h4⟩

theorem theorem_6_1_blocks (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ B : Finset V, Nonsep G B → IsTriSet G B ∨ TriFree G B) :
    ∃ l : List (Finset V), TreeLike l ∧ (∀ B ∈ l, Nonsep G B) ∧
      (∀ S : Finset V, Nonsep G S → 2 ≤ S.card → ∃ B ∈ l, S ⊆ B) ∧
      powerHull G 2 = {x | System61 G l x} := by
  obtain ⟨l, h1, h2, h3, h4⟩ := PSDPowered.theorem_6_1_blocks G hG
  refine ⟨l, (treeLike_iff l).2 h1, h2, h3, ?_⟩
  rw [show powerHull G 2 = PSDPowered.powerHull G 2 from rfl, h4]
  ext x
  exact (system61_iff G l x).symm

theorem corollary_6_2_cactus (G : SimpleGraph V) [DecidableRel G.Adj] (C : CactusCover G) :
    powerHull G 2 = {x | System62 G C.l x} :=
  PSDPowered.corollary_6_2_cactus G (cactusEquiv G C)

theorem corollary_6_2_blocks (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ B : Finset V, Nonsep G B →
      B.card ≤ 2 ∨ ∃ (v : ℕ → V) (m : ℕ), IsCycleSet G B v m) :
    ∃ l : List (Finset V), TreeLike l ∧ (∀ B ∈ l, Nonsep G B) ∧
      (∀ S : Finset V, Nonsep G S → 2 ≤ S.card → ∃ B ∈ l, S ⊆ B) ∧
      powerHull G 2 = {x | System62 G l x} := by
  obtain ⟨l, h1, h2, h3, h4⟩ := PSDPowered.corollary_6_2_blocks G hG
  exact ⟨l, (treeLike_iff l).2 h1, h2, h3, h4⟩

theorem identity_8_1 (G : SimpleGraph V) {r : ℝ} (hr : 0 < r) (l : List (Finset V))
    (hl : TreeLike l) (hcov : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B)
    (hcovV : ∀ i, ∃ B ∈ l, i ∈ B) :
    powerImage G r = splitImage G r l :=
  PSDPowered.identity_8_1 G hr l ((treeLike_iff l).1 hl) hcov hcovV

theorem reduction_attained_iff (H : SimpleGraph V) (k : ℕ) :
    (∃ A, Feasible (reductionGraph H k) A ∧ reductionObjective A = Fintype.card V) ↔
      ∃ f : V → Fin k → ℝ, (∀ i, f i ≠ 0) ∧ ∀ i j, H.Adj i j → ∑ a, f i a * f j a = 0 :=
  PSDPowered.reduction_attained_iff H k

theorem reductionValue_eq_card_iff (H : SimpleGraph V) (k : ℕ) :
    reductionValue H k = Fintype.card V ↔
      ∃ f : V → Fin k → ℝ, (∀ i, f i ≠ 0) ∧ ∀ i j, H.Adj i j → ∑ a, f i a * f j a = 0 :=
  PSDPowered.reductionValue_eq_card_iff H k

end Graphs

theorem mem_sqTri_iff_lift {p q s : ℝ} : (p, q, s) ∈ sqTri ↔ ∃ l, LiftPSD l p q s :=
  PSDPowered.mem_sqTri_iff_lift

theorem convex_powTri {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) : Convex ℝ (powTri r) :=
  PSDPowered.convex_powTri hr1 hr2

theorem two_prism {ι : Type*} [Fintype ι] {a b x : Fin 3 → EuclideanSpace ℝ ι}
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) (hx : Orthonormal ℝ x)
    (hab : ∀ i, ⟪a i, b i⟫_ℝ = 0) (hbx : ∀ i, ⟪b i, x i⟫_ℝ = 0)
    (hL : ∑ i, (1 - ∑ j, ⟪a j, b i⟫_ℝ ^ 2) + ∑ i, (1 - ∑ j, ⟪a j, x i⟫_ℝ ^ 2) ≤ 5 / 43)
    (i : Fin 3) : ∃! j, 1 / 2 < ⟪a j, x i⟫_ℝ ^ 2 :=
  PSDPowered.two_prism ha hb hx hab hbx hL i

section Gadget

variable {W : Type*} {C : Type*} [Fintype C] [DecidableEq C]

theorem gadget_identity (H : SimpleGraph W) (own : C → W) (κ : W → Fin 3)
    (hκ : ∀ u v, H.Adj u v → κ u ≠ κ v) :
    IsGreatest (gadgetObjective '' {A | Feasible (gadgetGraph H own) A})
      ((Fintype.card (GVert C) : ℝ) - 3) :=
  PSDPowered.gadget_identity H own κ hκ

theorem gadgetObjective_le {H : SimpleGraph W} {own : C → W}
    {A : Matrix (GVert C) (GVert C) ℝ} (hA : Feasible (gadgetGraph H own) A) :
    gadgetObjective A ≤ 6 * Fintype.card C :=
  PSDPowered.gadgetObjective_le hA

theorem gadget_complete (H : SimpleGraph W) (own : C → W) (κ : W → Fin 3)
    (hκ : ∀ u v, H.Adj u v → κ u ≠ κ v) :
    ∃ A, Feasible (gadgetGraph H own) A ∧ gadgetObjective A = 6 * Fintype.card C :=
  PSDPowered.gadget_complete H own κ hκ

end Gadget

section Sound

variable {W : Type*} [Fintype W] [DecidableEq W] {E : Type*} [Fintype E] [DecidableEq E]

theorem gadget_sound (H : SimpleGraph W) (ends : E → W × W)
    (hends : ∀ e, H.Adj (ends e).1 (ends e).2) {δ : ℝ}
    (hδ : ∀ κ : W → Fin 3, δ * Fintype.card E ≤ monoCount ends κ)
    {A : Matrix (GVert (E × Fin 2)) (GVert (E × Fin 2)) ℝ}
    (hA : Feasible (gadgetGraph H (edgeOwn ends)) A) :
    gadgetObjective A ≤ (1 - 5 * δ / 172) * (12 * Fintype.card E) :=
  PSDPowered.gadget_sound H ends hends hδ hA

theorem gadget_gap (H : SimpleGraph W) (ends : E → W × W)
    (hends : ∀ e, H.Adj (ends e).1 (ends e).2)
    (hδ : ∀ κ : W → Fin 3, 172 / 2925 * (Fintype.card E : ℝ) ≤ monoCount ends κ)
    {A : Matrix (GVert (E × Fin 2)) (GVert (E × Fin 2)) ℝ}
    (hA : Feasible (gadgetGraph H (edgeOwn ends)) A) :
    gadgetObjective A ≤ (1 - 1 / 585) * (12 * Fintype.card E) :=
  PSDPowered.gadget_gap H ends hends hδ hA

end Sound

end PSDPoweredImages
