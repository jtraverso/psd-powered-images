/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Powered images of sparse positive semidefinite cones: Challenge

The definitions and statements formalized from Paper III (Paper III of the PSD series,
*Powered images of sparse positive semidefinite cones*, Preprint 1.0,
doi:10.5281/zenodo.24989840). The definitions are those of `PSDPoweredSpec` (verbatim); the
statements are proved in `PSDPoweredSolution`.

Throughout, `V` is a finite vertex type and `G` a simple graph on `V`.

* `Feasible G A`: `A` is a correction of `G`: symmetric, `I + A ⪰ 0`, and `A_ij = 0` for
  non-adjacent `i, j` (diagonal included). `I + A` ranges over the real PSD matrices with unit
  diagonal supported on `G`.
* `powerImage G r` (`Q_r(G)`): the vectors `(|A_ij|^r)_{ij ∈ E}`; `powerHull G r` (`H_r(G)`) is
  its convex hull. Edge vectors are functions `G.edgeSet → ℝ`.
* `matchingVectors H`: incidence vectors of the matchings of `H`; its convex hull is the
  matching polytope.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

namespace PSDPoweredImages

section Graphs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Powered images -/

/-- `A` is a correction of `G`: symmetric, `I + A ⪰ 0`, zero off the edges (and on the
diagonal). -/
def Feasible (G : SimpleGraph V) (A : Matrix V V ℝ) : Prop :=
  A.IsHermitian ∧ ((1 : Matrix V V ℝ) + A).PosSemidef ∧ ∀ i j, ¬ G.Adj i j → A i j = 0

/-- The powered image `Q_r(G) = {(|A_ij|^r)_{ij ∈ E} : A feasible}`. -/
def powerImage (G : SimpleGraph V) (r : ℝ) : Set (G.edgeSet → ℝ) :=
  {x | ∃ A : Matrix V V ℝ, Feasible G A ∧
    ∀ i j (h : G.Adj i j), x ⟨s(i, j), G.mem_edgeSet.2 h⟩ = |A i j| ^ r}

/-- `H_r(G) = conv Q_r(G)`. -/
def powerHull (G : SimpleGraph V) (r : ℝ) : Set (G.edgeSet → ℝ) :=
  convexHull ℝ (powerImage G r)

/-- A polytope: the convex hull of a finite set. -/
def IsPolytope {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E) : Prop :=
  ∃ t : Set E, t.Finite ∧ s = convexHull ℝ t

open Classical in
/-- The incidence vectors of the matchings of `H`; their convex hull is the matching polytope
of `H`. -/
def matchingVectors (H : SimpleGraph V) : Set (H.edgeSet → ℝ) :=
  {x | ∃ M : H.Subgraph, M.IsMatching ∧ x = fun e : H.edgeSet => if (e : Sym2 V) ∈ M.edgeSet then (1 : ℝ) else 0}

/-! ## Tree-like lists of vertex sets -/

/-- The union of a list of vertex sets. -/
def unionOf (l : List (Finset V)) : Finset V := l.toFinset.biUnion id

/-- A list of vertex sets in which every member meets the union of the later members in at most
one vertex (an elimination order of a block-cut forest). -/
def TreeLike : List (Finset V) → Prop
  | [] => True
  | B :: l => TreeLike l ∧ (B ∩ unionOf l).card ≤ 1

/-- The `k`-th member of a list of vertex sets (empty out of range). -/
def blk (l : List (Finset V)) (k : ℕ) : Finset V := l.getD k ∅

/-- The powered image of `G[S]`, extended by zero to the remaining edges of `G`. -/
def localImage (G : SimpleGraph V) (r : ℝ) (S : Finset V) : Set (G.edgeSet → ℝ) :=
  {x | ∃ A : Matrix V V ℝ, Feasible G A ∧ (∀ i j, A i j ≠ 0 → i ∈ S ∧ j ∈ S) ∧
    ∀ i j (h : G.Adj i j), x ⟨s(i, j), G.mem_edgeSet.2 h⟩ = |A i j| ^ r}

/-- `U_r(G)` for a list `l` of blocks: sums over the blocks of local powered images on pairwise
disjoint selected sets `S_k ⊆ B_k`. -/
def assignmentImage (G : SimpleGraph V) (r : ℝ) (l : List (Finset V)) :
    Set (G.edgeSet → ℝ) :=
  {x | ∃ S : Fin l.length → Finset V, (∀ k, S k ⊆ blk l k) ∧
    (∀ k k', k ≠ k' → Disjoint (S k) (S k')) ∧
    ∃ y : Fin l.length → G.edgeSet → ℝ, (∀ k, y k ∈ localImage G r (S k)) ∧ x = ∑ k, y k}

/-! ## Blocks -/

/-- `S` is connected in `G`: every split of `S` into two nonempty parts has an edge across. -/
def ConnSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ P ⊆ S, P.Nonempty → (S \ P).Nonempty → ∃ i ∈ P, ∃ j ∈ S \ P, G.Adj i j

/-- `S` is nonseparable: nonempty, connected, and without cut vertex. -/
def Nonsep (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ConnSet G S ∧ (3 ≤ S.card → ∀ x ∈ S, ConnSet G (S.erase x))

/-! ## Cycles, cacti and theta subgraphs -/

/-- `i` and `j` are consecutive on the cycle `0, 1, …, m, 0`. -/
def Consec (m i j : ℕ) : Prop := j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = m) ∨ (i = m ∧ j = 0)

/-- `B` is the vertex set of the induced cycle `v 0 – v 1 – ⋯ – v m – v 0` (`m ≥ 2`). -/
def IsCycleSet (G : SimpleGraph V) (B : Finset V) (v : ℕ → V) (m : ℕ) : Prop :=
  2 ≤ m ∧ (∀ i j, i ≤ m → j ≤ m → v i = v j → i = j) ∧ (∀ p, p ∈ B ↔ ∃ i, i ≤ m ∧ v i = p) ∧
    ∀ i j, i ≤ m → j ≤ m → (G.Adj (v i) (v j) ↔ Consec m i j)

/-- A **cactus cover**: a tree-like list of vertex sets covering every edge, each member having at
most two vertices or carrying an induced cycle (the blocks of a cactus, leaf-first). -/
structure CactusCover (G : SimpleGraph V) where
  /-- The blocks, in a leaf-first order. -/
  l : List (Finset V)
  treeLike : TreeLike l
  cover : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B
  /-- The cyclic order of a cycle block. -/
  seq : Finset V → ℕ → V
  /-- The length minus one of a cycle block. -/
  len : Finset V → ℕ
  piece : ∀ B ∈ l, B.card ≤ 2 ∨ IsCycleSet G B (seq B) (len B)

/-- `G` is a cactus: its blocks are single vertices, edges or cycles. -/
def IsCactus (G : SimpleGraph V) : Prop := Nonempty (CactusCover G)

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

/-- The vertex set of the connected component of `v`. -/
def compSet (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter fun u => G.Reachable v u

/-- Every connected component is a triangle or a star. -/
def StarsAndTriangles (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, (∃ u w z, G.Adj u w ∧ G.Adj u z ∧ G.Adj w z ∧ compSet G v = {u, w, z}) ∨
    ∃ c, c ∈ compSet G v ∧ ∀ i j, i ∈ compSet G v → j ∈ compSet G v → G.Adj i j → i = c ∨ j = c

/-! ## The systems (6.1) and of Corollary 6.2 -/

/-- `G[B]`, as a graph on the vertex type `V` (vertices outside `B` isolated). -/
def blockGraph (G : SimpleGraph V) (B : Finset V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ i ∈ B ∧ j ∈ B
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- The edge `ij` of `G`. -/
def eIdx (G : SimpleGraph V) {i j : V} (h : G.Adj i j) : G.edgeSet := ⟨s(i, j), G.mem_edgeSet.2 h⟩

/-- An edge vector of `G` read on the edges of `G[B]`. -/
def toBlock (G : SimpleGraph V) (B : Finset V) (p : G.edgeSet → ℝ) :
    (blockGraph G B).edgeSet → ℝ :=
  fun e => p ⟨e.1,
    SimpleGraph.edgeSet_mono (show blockGraph G B ≤ G from fun _ _ h => h.1) e.2⟩

/-- `G[B]` has no triangle. -/
def TriFree (G : SimpleGraph V) (B : Finset V) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, G.Adj a b → G.Adj b c → ¬ G.Adj c a

/-- `B` is the vertex set of a triangle of `G`. -/
def IsTriSet (G : SimpleGraph V) (B : Finset V) : Prop :=
  ∃ a b c : V, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ B = {a, b, c}

/-- `∑_{e ∋ v} p_e`. -/
def deg (G : SimpleGraph V) [DecidableRel G.Adj] (p : G.edgeSet → ℝ) (v : V) : ℝ :=
  ∑ w, if h : G.Adj v w then p (eIdx G h) else 0

/-- `∑_{e ∋ v, e ⊆ B} p_e`. -/
def degIn (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (p : G.edgeSet → ℝ) (v : V) :
    ℝ :=
  ∑ w, if h : G.Adj v w then (if v ∈ B ∧ w ∈ B then p (eIdx G h) else 0) else 0

/-- `∑_{e ∈ E(G[B])} p_e` (each edge counted from both ends, then halved). -/
def edgeMass (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (p : G.edgeSet → ℝ) : ℝ :=
  (∑ v, degIn G B p v) / 2

open Classical in
/-- The term `λ_B` of a triangle member `B ∋ v` (zero otherwise). -/
def triLam (G : SimpleGraph V) (l : List (Finset V)) (lam : Fin l.length → ℝ) (v : V)
    (k : Fin l.length) : ℝ :=
  if IsTriSet G (blk l k) ∧ v ∈ blk l k then lam k else 0

open Classical in
/-- The term `(λ_B + (W_B)_{ij})/2` of a triangle member `B ⊇ {i, j}` (zero otherwise). -/
def triW (G : SimpleGraph V) (l : List (Finset V)) (lam : Fin l.length → ℝ)
    (W : Fin l.length → Matrix V V ℝ) (i j : V) (k : Fin l.length) : ℝ :=
  if IsTriSet G (blk l k) ∧ i ∈ blk l k ∧ j ∈ blk l k then (lam k + W k i j) / 2 else 0

/-- **The system (6.1)** for a cover `l` whose members are triangle-free or triangles: `p` lies
in the matching polytope of every triangle-free member, every triangle member carries a scalar
`λ_B` and a `3 × 3` PSD block `W_B` with diagonal `λ_B`, the degrees (with the `λ_B`) are at most
one, and `x = p + ∑_B (λ_B + W_B)/2` on the triangle edges. -/
def System61 (G : SimpleGraph V) [DecidableRel G.Adj] (l : List (Finset V))
    (x : G.edgeSet → ℝ) : Prop :=
  ∃ (p : G.edgeSet → ℝ) (lam : Fin l.length → ℝ) (W : Fin l.length → Matrix V V ℝ),
    (∀ e, 0 ≤ p e) ∧
    (∀ k : Fin l.length, TriFree G (blk l k) →
      toBlock G (blk l k) p ∈ convexHull ℝ (matchingVectors (blockGraph G (blk l k)))) ∧
    (∀ k : Fin l.length, IsTriSet G (blk l k) →
      0 ≤ lam k ∧ (∀ i ∈ blk l k, W k i i = lam k) ∧
      (∀ i ∈ blk l k, ∀ j ∈ blk l k, W k i j = W k j i) ∧
      (∀ y : V → ℝ, 0 ≤ ∑ i ∈ blk l k, ∑ j ∈ blk l k, y i * W k i j * y j) ∧
      lam k + edgeMass G (blk l k) p ≤ 1) ∧
    (∀ v, deg G p v + ∑ k, triLam G l lam v k ≤ 1) ∧
    ∀ i j (h : G.Adj i j), x (eIdx G h) = p (eIdx G h) + ∑ k, triW G l lam W i j k

/-- **The system of Corollary 6.2**: the system (6.1) in which the matching polytope of every
triangle-free member is replaced by the degree inequalities and, for odd `|B|`, the inequality
`∑_{e ∈ E(B)} p_e ≤ (|B| - 1)/2`. -/
def System62 (G : SimpleGraph V) [DecidableRel G.Adj] (l : List (Finset V))
    (x : G.edgeSet → ℝ) : Prop :=
  ∃ (p : G.edgeSet → ℝ) (lam : Fin l.length → ℝ) (W : Fin l.length → Matrix V V ℝ),
    (∀ e, 0 ≤ p e) ∧
    (∀ k : Fin l.length, TriFree G (blk l k) →
      (∀ v ∈ blk l k, degIn G (blk l k) p v ≤ 1) ∧
      (Odd (blk l k).card → edgeMass G (blk l k) p ≤ (((blk l k).card : ℝ) - 1) / 2)) ∧
    (∀ k : Fin l.length, IsTriSet G (blk l k) →
      0 ≤ lam k ∧ (∀ i ∈ blk l k, W k i i = lam k) ∧
      (∀ i ∈ blk l k, ∀ j ∈ blk l k, W k i j = W k j i) ∧
      (∀ y : V → ℝ, 0 ≤ ∑ i ∈ blk l k, ∑ j ∈ blk l k, y i * W k i j * y j) ∧
      lam k + edgeMass G (blk l k) p ≤ 1) ∧
    (∀ v, deg G p v + ∑ k, triLam G l lam v k ≤ 1) ∧
    ∀ i j (h : G.Adj i j), x (eIdx G h) = p (eIdx G h) + ∑ k, triW G l lam W i j k

/-! ## The identity (8.1) -/

/-- The right-hand side of (8.1): `x_ij = (d_iB d_jB)^{r/2} z^B_ij` for the member `B ∋ i, j`,
with `z^B ∈ Q_r(G[B])` (extended by zero), `d ≥ 0` and `∑_{B ∋ i} d_iB = 1`. -/
def splitImage (G : SimpleGraph V) (r : ℝ) (l : List (Finset V)) : Set (G.edgeSet → ℝ) :=
  {x | ∃ (d : Fin l.length → V → ℝ) (z : Fin l.length → G.edgeSet → ℝ),
    (∀ (k : Fin l.length) i, 0 ≤ d k i) ∧
    (∀ i, ∑ k ∈ Finset.univ.filter (fun k : Fin l.length => i ∈ blk l k), d k i = 1) ∧
    (∀ (k : Fin l.length), z k ∈ localImage G r (blk l k)) ∧
    ∀ (k : Fin l.length) (i j : V) (h : G.Adj i j), i ∈ blk l k → j ∈ blk l k →
      x (eIdx G h) = (d k i * d k j) ^ (r / 2) * z k (eIdx G h)}

/-! ## The reduction of Theorem 7.2 -/

/-- The reduction graph: complement of `H` on `V`, plus `k` independent anchors joined to all
of `V`. -/
def reductionGraph (H : SimpleGraph V) (k : ℕ) : SimpleGraph (V ⊕ Fin k) :=
  SimpleGraph.fromRel fun x y =>
    Sum.elim (fun i => Sum.elim (fun j => ¬ H.Adj i j) (fun _ => True) y)
      (fun _ => Sum.elim (fun _ => True) (fun _ => False) y) x

/-- The objective `∑_e w_e A_e²` with weight one on anchor edges and zero elsewhere. -/
def reductionObjective {k : ℕ} (A : Matrix (V ⊕ Fin k) (V ⊕ Fin k) ℝ) : ℝ :=
  ∑ i, ∑ a, A (.inl i) (.inr a) ^ 2

/-- The optimal value `Φ` of the reduction instance (weights one on anchor edges). -/
def reductionValue (H : SimpleGraph V) (k : ℕ) : ℝ :=
  sSup (reductionObjective '' {A | Feasible (reductionGraph H k) A})

end Graphs

/-! ## The triangle -/

/-- The quadratic form of the correlation matrix `[[1,a,b],[a,1,c],[b,c,1]]`. -/
def corrQ (a b c y₁ y₂ y₃ : ℝ) : ℝ :=
  y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + 2 * a * y₁ * y₂ + 2 * b * y₁ * y₃ + 2 * c * y₂ * y₃

/-- The correlation matrix `[[1,a,b],[a,1,c],[b,c,1]]` is positive semidefinite. -/
def CorrPSD (a b c : ℝ) : Prop := ∀ y₁ y₂ y₃, 0 ≤ corrQ a b c y₁ y₂ y₃

/-- `Q₂(K₃)`: squared off-diagonal entries of real three-by-three correlation matrices. -/
def sqTri : Set (ℝ × ℝ × ℝ) :=
  {x | ∃ a b c : ℝ, CorrPSD a b c ∧ x = (a ^ 2, b ^ 2, c ^ 2)}

/-- The quadratic form of the lifted matrix `W` with diagonal `λ` and `W_ij = 2 x_ij - λ`. -/
def liftQ (l p q s y₁ y₂ y₃ : ℝ) : ℝ :=
  l * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2) + 2 * (2 * p - l) * y₁ * y₂ + 2 * (2 * q - l) * y₁ * y₃ +
    2 * (2 * s - l) * y₂ * y₃

/-- The lifted system (2.3): `0 ≤ λ ≤ 1` and `W ⪰ 0`. -/
def LiftPSD (l p q s : ℝ) : Prop := 0 ≤ l ∧ l ≤ 1 ∧ ∀ y₁ y₂ y₃, 0 ≤ liftQ l p q s y₁ y₂ y₃

/-- `Q_r(K₃)`: absolute `r`-th powers of the off-diagonal entries of the real three-by-three
correlation matrices. -/
def powTri (r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | ∃ a b c : ℝ, CorrPSD a b c ∧ x = (|a| ^ r, |b| ^ r, |c| ^ r)}

/-! ## The two-prism gadget of Theorem 7.3 -/

section Gadget

variable {W : Type*} {C : Type*} [Fintype C] [DecidableEq C]

/-- Vertices of the gadget: palette `inl j`; copy vertices `inr (c, 0, i)` (`b_i`) and
`inr (c, 1, i)` (`x_i`); the copy `c` belongs to the vertex `own c` of `H`. -/
abbrev GVert (C : Type*) := Fin 3 ⊕ (C × Fin 2 × Fin 3)

/-- The orthogonality constraints (non-edges) of the gadget: the palette is orthonormal, `b_i ⊥
a_i`, each copy carries two orthonormal triples with `b_i ⊥ x_i`, and `x_0 ⊥ x'_0` for copies
owned by adjacent vertices of `H`. -/
def gCons (H : SimpleGraph W) (own : C → W) : GVert C → GVert C → Prop
  | .inl j, .inl j' => j ≠ j'
  | .inl j, .inr (_, s, i) => s = 0 ∧ i = j
  | .inr (_, s, i), .inl j => s = 0 ∧ i = j
  | .inr (c, s, i), .inr (c', s', i') =>
      (c = c' ∧ s = s' ∧ i ≠ i') ∨ (c = c' ∧ s ≠ s' ∧ i = i') ∨
        (s = 1 ∧ s' = 1 ∧ i = 0 ∧ i' = 0 ∧ H.Adj (own c) (own c'))

/-- The gadget graph: distinct vertices without an orthogonality constraint. -/
def gadgetGraph (H : SimpleGraph W) (own : C → W) : SimpleGraph (GVert C) where
  Adj x y := x ≠ y ∧ ¬ gCons H own x y
  symm := ⟨fun x y h => ⟨h.1.symm, fun h' => h.2 (by
    rcases x with j | ⟨c, s, i⟩ <;> rcases y with j' | ⟨c', s', i'⟩
    · exact fun e => h' e.symm
    · exact h'
    · exact h'
    · rcases h' with ⟨e1, e2, h'⟩ | ⟨e1, h', e3⟩ | ⟨h1, h2, h3, h4, h5⟩
      · exact Or.inl ⟨e1.symm, e2.symm, fun e => h' e.symm⟩
      · exact Or.inr (Or.inl ⟨e1.symm, fun e => h' e.symm, e3.symm⟩)
      · exact Or.inr (Or.inr ⟨h2, h1, h4, h3, h5.symm⟩))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The objective: weight one on the palette–copy edges, `∑_{y, j} A(y, a_j)²`. -/
def gadgetObjective (A : Matrix (GVert C) (GVert C) ℝ) : ℝ :=
  ∑ y : C × Fin 2 × Fin 3, ∑ j : Fin 3, A (.inr y) (.inl j) ^ 2

end Gadget

section Sound

variable {W : Type*} [Fintype W] [DecidableEq W] {E : Type*} [Fintype E] [DecidableEq E]

/-- The owners of the copies `E × Fin 2` for a multigraph `ends : E → W × W`: `(e, 0)` belongs
to the first endpoint of `e` and `(e, 1)` to the second. -/
def edgeOwn (ends : E → W × W) : E × Fin 2 → W :=
  fun c => if c.2 = 0 then (ends c.1).1 else (ends c.1).2

/-- The number of monochromatic edges (with multiplicity) of a 3-coloring. -/
def monoCount (ends : E → W × W) (κ : W → Fin 3) : ℕ :=
  (Finset.univ.filter fun e => κ (ends e).1 = κ (ends e).2).card

end Sound

end PSDPoweredImages

/-! # The statements -/

namespace PSDPoweredImages

section Graphs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 3.1.** For `r > 0`, `H_r(G)` is a polytope iff `G` is triangle-free (`r ≥ 2`) or
a matching (`0 < r < 2`). -/
theorem isPolytope_powerHull_iff (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℝ} (hr : 0 < r) :
    IsPolytope (powerHull G r) ↔
      if 2 ≤ r then (∀ i j k, G.Adj i j → G.Adj j k → ¬ G.Adj k i)
      else ∀ v, G.degree v ≤ 1 := by
  sorry

/-- **Corollary 3.2.** For `r > 0`, `H_r(G)` is a polytope iff it is the matching polytope
`conv{matchings of G}`. -/
theorem isPolytope_powerHull_iff_eq_matchingHull (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℝ} (hr : 0 < r) :
    IsPolytope (powerHull G r) ↔ powerHull G r = convexHull ℝ (matchingVectors G) := by
  sorry

/-- **Theorem 4.1.** Convexity of `Q_r(G)` in the five ranges of `r`. -/
theorem theorem_4_1 (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ r : ℝ, 0 < r → r < 1 → (Convex ℝ (powerImage G r) ↔ G.IsAcyclic)) ∧
    (Convex ℝ (powerImage G 1) ↔ IsEmpty (Theta G)) ∧
    (Nonempty V → (Convex ℝ (powerImage G 1) ↔ IsCactus G)) ∧
    (∀ r : ℝ, 1 < r → r ≤ 2 → (Convex ℝ (powerImage G r) ↔ StarsAndTriangles G)) ∧
    (∀ r : ℝ, 2 < r → (Convex ℝ (powerImage G r) ↔ ∀ v, G.degree v ≤ 1)) := by
  sorry

/-- **Theorem 5.2 (blocks).** For `r ≥ 2`, `H_r(G) = conv U_r(G)` on the blocks of `G`. -/
theorem block_assignment_identity_blocks (G : SimpleGraph V) {r : ℝ} (hr : 2 ≤ r) :
    ∃ l : List (Finset V), TreeLike l ∧ (∀ B ∈ l, Nonsep G B) ∧
      (∀ S : Finset V, Nonsep G S → 2 ≤ S.card → ∃ B ∈ l, S ⊆ B) ∧
      powerHull G r = convexHull ℝ (assignmentImage G r l) := by
  sorry

/-- **Theorem 6.1 (blocks).** If every block is a triangle or triangle-free, `H₂(G)` is the
projection of the system (6.1) on the blocks of `G`. -/
theorem theorem_6_1_blocks (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ B : Finset V, Nonsep G B → IsTriSet G B ∨ TriFree G B) :
    ∃ l : List (Finset V), TreeLike l ∧ (∀ B ∈ l, Nonsep G B) ∧
      (∀ S : Finset V, Nonsep G S → 2 ≤ S.card → ∃ B ∈ l, S ⊆ B) ∧
      powerHull G 2 = {x | System61 G l x} := by
  sorry

/-- **Corollary 6.2 (cactus cover).** -/
theorem corollary_6_2_cactus (G : SimpleGraph V) [DecidableRel G.Adj] (C : CactusCover G) :
    powerHull G 2 = {x | System62 G C.l x} := by
  sorry

/-- **Corollary 6.2 (blocks).** If every nonseparable set has at most two vertices or is an
induced cycle, `H₂(G)` is the projection of the linear-plus-`3 × 3` system `System62` on the
blocks of `G`. -/
theorem corollary_6_2_blocks (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ B : Finset V, Nonsep G B →
      B.card ≤ 2 ∨ ∃ (v : ℕ → V) (m : ℕ), IsCycleSet G B v m) :
    ∃ l : List (Finset V), TreeLike l ∧ (∀ B ∈ l, Nonsep G B) ∧
      (∀ S : Finset V, Nonsep G S → 2 ≤ S.card → ∃ B ∈ l, S ⊆ B) ∧
      powerHull G 2 = {x | System62 G l x} := by
  sorry

/-- **The identity (8.1).** -/
theorem identity_8_1 (G : SimpleGraph V) {r : ℝ} (hr : 0 < r) (l : List (Finset V))
    (hl : TreeLike l) (hcov : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B)
    (hcovV : ∀ i, ∃ B ∈ l, i ∈ B) :
    powerImage G r = splitImage G r l := by
  sorry

/-- **Theorem 7.2, the reduction (attainment).** -/
theorem reduction_attained_iff (H : SimpleGraph V) (k : ℕ) :
    (∃ A, Feasible (reductionGraph H k) A ∧ reductionObjective A = Fintype.card V) ↔
      ∃ f : V → Fin k → ℝ, (∀ i, f i ≠ 0) ∧ ∀ i j, H.Adj i j → ∑ a, f i a * f j a = 0 := by
  sorry

/-- **Theorem 7.2, the reduction (optimal value).** -/
theorem reductionValue_eq_card_iff (H : SimpleGraph V) (k : ℕ) :
    reductionValue H k = Fintype.card V ↔
      ∃ f : V → Fin k → ℝ, (∀ i, f i ≠ 0) ∧ ∀ i j, H.Adj i j → ∑ a, f i a * f j a = 0 := by
  sorry

end Graphs

/-- **Proposition 2.2.** `Q₂(K₃)` is the projection of the lifted system (2.3). -/
theorem mem_sqTri_iff_lift {p q s : ℝ} : (p, q, s) ∈ sqTri ↔ ∃ l, LiftPSD l p q s := by
  sorry

/-- **Lemma 4.2.** `Q_r(K₃)` is convex for `1 < r ≤ 2`. -/
theorem convex_powTri {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) : Convex ℝ (powTri r) := by
  sorry

/-- **Appendix A (two-prism bound).** Orthonormal triples `a, b, x` with `a_i ⊥ b_i`,
`b_i ⊥ x_i` and total projection loss at most `5/43` onto `span a`: every `x_i` has squared
overlap above `1/2` with exactly one `a_j`. -/
theorem two_prism {ι : Type*} [Fintype ι] {a b x : Fin 3 → EuclideanSpace ℝ ι}
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) (hx : Orthonormal ℝ x)
    (hab : ∀ i, ⟪a i, b i⟫_ℝ = 0) (hbx : ∀ i, ⟪b i, x i⟫_ℝ = 0)
    (hL : ∑ i, (1 - ∑ j, ⟪a j, b i⟫_ℝ ^ 2) + ∑ i, (1 - ∑ j, ⟪a j, x i⟫_ℝ ^ 2) ≤ 5 / 43)
    (i : Fin 3) : ∃! j, 1 / 2 < ⟪a j, x i⟫_ℝ ^ 2 := by
  sorry

section Gadget

variable {W : Type*} {C : Type*} [Fintype C] [DecidableEq C]

/-- **Theorem 7.3, completeness.** A proper 3-coloring of `H` gives the value `|V(G)| - 3`. -/
theorem gadget_identity (H : SimpleGraph W) (own : C → W) (κ : W → Fin 3)
    (hκ : ∀ u v, H.Adj u v → κ u ≠ κ v) :
    IsGreatest (gadgetObjective '' {A | Feasible (gadgetGraph H own) A})
      ((Fintype.card (GVert C) : ℝ) - 3) := by
  sorry

/-- **Theorem 7.3, upper bound.** -/
theorem gadgetObjective_le {H : SimpleGraph W} {own : C → W}
    {A : Matrix (GVert C) (GVert C) ℝ} (hA : Feasible (gadgetGraph H own) A) :
    gadgetObjective A ≤ 6 * Fintype.card C := by
  sorry

/-- **Theorem 7.3, completeness (attained value).** -/
theorem gadget_complete (H : SimpleGraph W) (own : C → W) (κ : W → Fin 3)
    (hκ : ∀ u v, H.Adj u v → κ u ≠ κ v) :
    ∃ A, Feasible (gadgetGraph H own) A ∧ gadgetObjective A = 6 * Fintype.card C := by
  sorry

end Gadget

section Sound

variable {W : Type*} [Fintype W] [DecidableEq W] {E : Type*} [Fintype E] [DecidableEq E]

/-- **Theorem 7.3, soundness.** If every 3-coloring of the multigraph `(W, E, ends)` leaves at
least `δ |E|` monochromatic edges, every feasible correction of the gadget has objective at most
`(1 - 5δ/172) · 12|E|`. -/
theorem gadget_sound (H : SimpleGraph W) (ends : E → W × W)
    (hends : ∀ e, H.Adj (ends e).1 (ends e).2) {δ : ℝ}
    (hδ : ∀ κ : W → Fin 3, δ * Fintype.card E ≤ monoCount ends κ)
    {A : Matrix (GVert (E × Fin 2)) (GVert (E × Fin 2)) ℝ}
    (hA : Feasible (gadgetGraph H (edgeOwn ends)) A) :
    gadgetObjective A ≤ (1 - 5 * δ / 172) * (12 * Fintype.card E) := by
  sorry

/-- **Theorem 7.3, the gap** for `δ = 172/2925`: `(1 - 1/585) · 12|E|`. -/
theorem gadget_gap (H : SimpleGraph W) (ends : E → W × W)
    (hends : ∀ e, H.Adj (ends e).1 (ends e).2)
    (hδ : ∀ κ : W → Fin 3, 172 / 2925 * (Fintype.card E : ℝ) ≤ monoCount ends κ)
    {A : Matrix (GVert (E × Fin 2)) (GVert (E × Fin 2)) ℝ}
    (hA : Feasible (gadgetGraph H (edgeOwn ends)) A) :
    gadgetObjective A ≤ (1 - 1 / 585) * (12 * Fintype.card E) := by
  sorry

end Sound

end PSDPoweredImages
