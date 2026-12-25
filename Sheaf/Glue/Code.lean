/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.Tree
import Sheaf.Glue.Quot

/-!
# The universe of sheaves with gluing: the codes, the relation of elements and the equality of codes

Let `K` be a preorder with a topology and `Bs` a family of base types. The codes `Cd Bs p L` are indexed by a stage `p`
and by the types `L` of their local values at the stages below `p`. A raw element at a stage `q` is a family of local
values over the stages below `q`, so restriction is reindexing, for elements and for codes. The formers are the base
codes (`base`), `Π` (`pi`), `Σ` (`sigma`), the proofs of a family of propositions (`prf`), the W-type (`w`), whose
local values are the trees of `Sheaf/Glue/Tree.lean`, the quotient by a relation (`quot`), whose local values are the
local elements of `Sheaf/Glue/Local.lean` with the relation of `Sheaf/Glue/Quot.lean`, and the amalgamation of a
family of codes over a cover of `p` (`glue`).

* `Cd.rel a b q`: the relation of an element of `a` and an element of `b` at a stage `q` below the stages of both
  codes. `Cd.eq a b q`: the equality of the two codes at `q`. Both are defined by recursion on the first code and
  then on the second. Every clause holds on a cover of `q`.
* `Cd.rel_mono`, `Cd.eq_mono`: both are stable under restriction. `Cd.rel_loc`, `Cd.eq_loc`: both have local
  character, so they are closed sieves and the universe is separated.
* `Cd.rel_symm_iff`, `Cd.eq_symm_iff`: both are symmetric.
* `Cd.Pc`, `Cd.piece`: the pieces of a code at a stage. A code that is not glued is its only piece; the pieces of a
  glued code are the codes of its family. `Cd.rel_pieces`, `Cd.eq_pieces`: both relations are determined by the
  pieces of the two codes.
* `Cd.Law3`, `Cd.laws`: both relations are Euclidean and transitive, for every triple of codes at three stages.
  `Cd.Law3.of_pieces` reduces a triple to the triples of the pieces; `Cd.law_pi`, `Cd.law_sigma`, `Cd.law_prf`,
  `Cd.law_base`, `Cd.law_w`, `Cd.law_quot` are the triples of one former.
* `Cd.eq_symm`, `Cd.eq_trans`, `Cd.eq_left`, `Cd.eq_right`, `Cd.rel_symm`, `Cd.rel_trans`, `Cd.rel_left`,
  `Cd.rel_right`: the laws of a partial equivalence relation.
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K]

/-- The relation of sections of trees is monotone in the relation of shapes and antitone in the relation of
positions. -/
theorem SR_imp {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)}
    {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
    {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
    {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
      Sec.{v, u} (M q h x d) s k → Prop}
    {L' : ∀ q, K.le q p' → Type (max v u)} {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
    {M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)}
    {E' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x) s (k : K.le s q),
      Sec.{v, u} (M' q h x d) s k → Prop}
    {RA RA' : ShapeRel.{v, u} L L'} {RB RB' : PosRel.{v, u} M M'}
    (hA : ∀ t k k' x x', RA t k k' x x' → RA' t k k' x x')
    (hB : ∀ s hs x d s' hs' x' d' t k k' y y', RB' s hs x d s' hs' x' d' t k k' y y' →
      RB s hs x d s' hs' x' d' t k k' y y')
    {q : K.P} {h : K.le q p} {h' : K.le q p'} {z : Sec.{v, u} (Tr L D M E) q h}
    {z' : Sec.{v, u} (Tr L' D' M' E') q h'} (H : SR RA RB q h h' z z') : SR RA' RB' q h h' z z' :=
  Loc.mono (fun _ _ G t kt => ⟨NR_imp hA hB _ _ _ _ _ (G t kt).1, NR_imp hA hB _ _ _ _ _ (G t kt).2⟩) H

/-! ## The codes -/

variable (Bs : Base.{v, u} K)

/-- Codes at a stage `p`, indexed by the types of their local values at the stages below `p`. -/
inductive Cd : (p : K.P) → (∀ q, K.le q p → Type (max v u)) → Type (max v u + 1) where
  /-- A base code. -/
  | base {p : K.P} (t : Bs.T p) : Cd p (Bs.L t)
  /-- The dependent product: a local value at `q` is a function on the elements of the domain at `q`. -/
  | pi {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} (D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop)
      {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
      (a : Cd p L) (b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd q (M q h x d)) :
      Cd p (fun q h => (x : Sec.{v, u} L q h) → (d : D q h x) → Sec.{v, u} (M q h x d) q (K.refl q))
  /-- The dependent sum. -/
  | sigma {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} (D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop)
      {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
      (a : Cd p L) (b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd q (M q h x d)) :
      Cd p (fun q h => (x : Sec.{v, u} L q h) × (d : PLift (D q h x)) × Sec.{v, u} (M q h x d.down) q (K.refl q))
  /-- The proofs of a proposition, given at every stage below `p`. One local value. -/
  | prf {p : K.P} (G : ∀ q, K.le q p → Prop) : Cd p (fun _ _ => PUnit.{max v u + 1})
  /-- The W-type: trees with shapes in `a` and positions in the family `b`, with a node for gluing. -/
  | w {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} (D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop)
      {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
      (a : Cd p L) (b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd q (M q h x d))
      (E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
        Sec.{v, u} (M q h x d) s k → Prop) :
      Cd p (fun q h => Tr L D M E q h)
  /-- The quotient of `a` by a relation given at every stage. Its local values are local elements: a raw element of
  `a`, or the gluing of local elements over a cover. -/
  | quot {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} (D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop)
      (a : Cd p L) (R : ∀ q (h : K.le q p), Sec.{v, u} L q h → Sec.{v, u} L q h → Prop) :
      Cd p (fun q h => LE.{v, u} L q h)
  /-- The amalgamation of a family of codes over a cover of `p`. A local value at `q` is an element at `q` of the
  code of each witness that `q` is in the cover. -/
  | glue {p : K.P} (C : Cover K p) {L : ∀ q (h : K.le q p), C.C q h → ∀ s, K.le s q → Type (max v u)}
      (φ : ∀ q (h : K.le q p) (m : C.C q h), Cd q (L q h m)) :
      Cd p (fun q h => (m : C.C q h) → Sec.{v, u} (L q h m) q (K.refl q))

namespace Cd

variable {Bs}

/-! ## The relation of elements -/

/-- The relation of a base code with a code. -/
def relBase {p : K.P} (t : Bs.T p) : {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' →
    (q : K.P) → (h : K.le q p) → (h' : K.le q p') → Sec.{v, u} (Bs.L t) q h → Sec.{v, u} L' q h' → Prop
  | _, _, .base t', q, h, h', x, y => Bs.r t t' q h h' x y
  | _, _, .pi _ _ _, q, _, _, _, _ => Bot q
  | _, _, .sigma _ _ _, q, _, _, _, _ => Bot q
  | _, _, .prf _, q, _, _, _, _ => Bot q
  | _, _, .w _ _ _ _, q, _, _, _, _ => Bot q
  | _, _, .quot _ _ _, q, _, _, _, _ => Bot q
  | _, _, .glue C ψ, q, h, h', x, y => Loc q (fun s k => ∀ m : C.C s (K.trans k h'),
      relBase t (ψ s (K.trans k h') m) s (K.trans k h) (K.refl s) (rs x k) (y s k m))

/-- The relation of a code of proofs with a code. Two proofs are related at `q` when both propositions hold on a
cover of `q`. -/
def relPrf {p : K.P} (G : ∀ q, K.le q p → Prop) : {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} →
    Cd Bs p' L' → (q : K.P) → (h : K.le q p) → (h' : K.le q p') →
    Sec.{v, u} (fun _ _ => PUnit.{max v u + 1}) q h → Sec.{v, u} L' q h' → Prop
  | _, _, .base _, q, _, _, _, _ => Bot q
  | _, _, .pi _ _ _, q, _, _, _, _ => Bot q
  | _, _, .sigma _ _ _, q, _, _, _, _ => Bot q
  | _, _, .prf G', q, h, h', _, _ => Loc q (fun s k => G s (K.trans k h) ∧ G' s (K.trans k h'))
  | _, _, .w _ _ _ _, q, _, _, _, _ => Bot q
  | _, _, .quot _ _ _, q, _, _, _, _ => Bot q
  | _, _, .glue C ψ, q, h, h', x, y => Loc q (fun s k => ∀ m : C.C s (K.trans k h'),
      relPrf G (ψ s (K.trans k h') m) s (K.trans k h) (K.refl s) (rs x k) (y s k m))

section Dep

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}

/-- The relation of a product with a code, from the relations of its components. Two Kripke functions are related at
`q` when, on a cover of `q`, their values at a stage and at a later stage are related at related arguments, in both
directions. -/
def relPi
    (ra : {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (q : K.P) → (h : K.le q p) →
      (h' : K.le q p') → Sec.{v, u} L q h → Sec.{v, u} L' q h' → Prop)
    (rb : (q : K.P) → (h : K.le q p) → (x : Sec.{v, u} L q h) → (d : D q h x) → {p' : K.P} →
      {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (s : K.P) → (k : K.le s q) → (k' : K.le s p') →
      Sec.{v, u} (M q h x d) s k → Sec.{v, u} L' s k' → Prop) :
    {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (q : K.P) → (h : K.le q p) →
      (h' : K.le q p') →
      Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) → (d : D q h x) → Sec.{v, u} (M q h x d) q (K.refl q)) q h →
      Sec.{v, u} L' q h' → Prop
  | _, _, .base _, q, _, _, _, _ => Bot q
  | _, _, .pi D' a' b', q, h, h', f, g => Loc q (fun s k => ∀ t (kt : K.le t s),
      (∀ (x : Sec.{v, u} L s (K.trans k h)) (x' : Sec.{v, u} _ t (K.trans kt (K.trans k h')))
          (d : D s _ x) (d' : D' t _ x'),
        ra a' t (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h')) (rs x kt) x' →
        rb s (K.trans k h) x d (b' t _ x' d') t kt (K.refl t) (rs (f s k x d) kt) (g t (K.trans kt k) x' d')) ∧
      (∀ (x : Sec.{v, u} L t (K.trans kt (K.trans k h))) (x' : Sec.{v, u} _ s (K.trans k h'))
          (d : D t _ x) (d' : D' s _ x'),
        ra a' t (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h')) x (rs x' kt) →
        rb t (K.trans kt (K.trans k h)) x d (b' s _ x' d') t (K.refl t) kt (f t (K.trans kt k) x d)
          (rs (g s k x' d') kt)))
  | _, _, .sigma _ _ _, q, _, _, _, _ => Bot q
  | _, _, .prf _, q, _, _, _, _ => Bot q
  | _, _, .w _ _ _ _, q, _, _, _, _ => Bot q
  | _, _, .quot _ _ _, q, _, _, _, _ => Bot q
  | _, _, .glue C ψ, q, h, h', x, y => Loc q (fun s k => ∀ m : C.C s (K.trans k h'),
      relPi ra rb (ψ s (K.trans k h') m) s (K.trans k h) (K.refl s) (rs x k) (y s k m))

/-- The relation of a sum with a code, from the relations of its components. -/
def relSigma
    (ra : {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (q : K.P) → (h : K.le q p) →
      (h' : K.le q p') → Sec.{v, u} L q h → Sec.{v, u} L' q h' → Prop)
    (rb : (q : K.P) → (h : K.le q p) → (x : Sec.{v, u} L q h) → (d : D q h x) → {p' : K.P} →
      {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (s : K.P) → (k : K.le s q) → (k' : K.le s p') →
      Sec.{v, u} (M q h x d) s k → Sec.{v, u} L' s k' → Prop) :
    {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (q : K.P) → (h : K.le q p) →
      (h' : K.le q p') →
      Sec.{v, u} (fun q h => (x : Sec.{v, u} L q h) × (d : PLift (D q h x)) ×
        Sec.{v, u} (M q h x d.down) q (K.refl q)) q h →
      Sec.{v, u} L' q h' → Prop
  | _, _, .base _, q, _, _, _, _ => Bot q
  | _, _, .pi _ _ _, q, _, _, _, _ => Bot q
  | _, _, .sigma _ a' b', q, h, h', z, z' => Loc q (fun s k => ∀ t (kt : K.le t s),
      (ra a' t (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h')) (rs (z s k).1 kt) (z' t (K.trans kt k)).1 ∧
        rb s (K.trans k h) (z s k).1 (z s k).2.1.down
          (b' t _ (z' t (K.trans kt k)).1 (z' t (K.trans kt k)).2.1.down) t kt (K.refl t)
          (rs (z s k).2.2 kt) (z' t (K.trans kt k)).2.2) ∧
      (ra a' t (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h')) (z t (K.trans kt k)).1 (rs (z' s k).1 kt) ∧
        rb t (K.trans kt (K.trans k h)) (z t (K.trans kt k)).1 (z t (K.trans kt k)).2.1.down
          (b' s _ (z' s k).1 (z' s k).2.1.down) t (K.refl t) kt
          (z t (K.trans kt k)).2.2 (rs (z' s k).2.2 kt)))
  | _, _, .prf _, q, _, _, _, _ => Bot q
  | _, _, .w _ _ _ _, q, _, _, _, _ => Bot q
  | _, _, .quot _ _ _, q, _, _, _, _ => Bot q
  | _, _, .glue C ψ, q, h, h', x, y => Loc q (fun s k => ∀ m : C.C s (K.trans k h'),
      relSigma ra rb (ψ s (K.trans k h') m) s (K.trans k h) (K.refl s) (rs x k) (y s k m))

/-- The relation of a W-type with a code, from the relations of its components: the relation of two sections of
trees, with the relations of the codes of shapes and of the codes of positions. -/
def relW {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
      Sec.{v, u} (M q h x d) s k → Prop}
    (ra : {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (q : K.P) → (h : K.le q p) →
      (h' : K.le q p') → Sec.{v, u} L q h → Sec.{v, u} L' q h' → Prop)
    (rb : (q : K.P) → (h : K.le q p) → (x : Sec.{v, u} L q h) → (d : D q h x) → {p' : K.P} →
      {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (s : K.P) → (k : K.le s q) → (k' : K.le s p') →
      Sec.{v, u} (M q h x d) s k → Sec.{v, u} L' s k' → Prop) :
    {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (q : K.P) → (h : K.le q p) →
      (h' : K.le q p') → Sec.{v, u} (fun q h => Tr L D M E q h) q h → Sec.{v, u} L' q h' → Prop
  | _, _, .base _, q, _, _, _, _ => Bot q
  | _, _, .pi _ _ _, q, _, _, _, _ => Bot q
  | _, _, .sigma _ _ _, q, _, _, _, _ => Bot q
  | _, _, .prf _, q, _, _, _, _ => Bot q
  | _, _, .w D' a' b' E', q, h, h', z, z' =>
    SR (E := E) (E' := E') (fun t k k' => ra a' t k k')
      (fun s hs x d s' hs' x' d' t k k' => rb s hs x d (b' s' hs' x' d') t k k') q h h' z z'
  | _, _, .quot _ _ _, q, _, _, _, _ => Bot q
  | _, _, .glue C ψ, q, h, h', x, y => Loc q (fun s k => ∀ m : C.C s (K.trans k h'),
      relW ra rb (ψ s (K.trans k h') m) s (K.trans k h) (K.refl s) (rs x k) (y s k m))

end Dep

/-- The relation of a quotient with a code, from the relation of the underlying code: the relation of two sections of
local elements, for the relation of the raw elements of two quotients. -/
def relQuot {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} (D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop)
    (R : ∀ q (h : K.le q p), Sec.{v, u} L q h → Sec.{v, u} L q h → Prop)
    (ra : {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (q : K.P) → (h : K.le q p) →
      (h' : K.le q p') → Sec.{v, u} L q h → Sec.{v, u} L' q h' → Prop) :
    {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (q : K.P) → (h : K.le q p) →
      (h' : K.le q p') → Sec.{v, u} (fun q h => LE.{v, u} L q h) q h → Sec.{v, u} L' q h' → Prop
  | _, _, .base _, q, _, _, _, _ => Bot q
  | _, _, .pi _ _ _, q, _, _, _, _ => Bot q
  | _, _, .sigma _ _ _, q, _, _, _, _ => Bot q
  | _, _, .prf _, q, _, _, _, _ => Bot q
  | _, _, .w _ _ _ _, q, _, _, _, _ => Bot q
  | _, _, .quot D' a' R', _, _, _, z, z' => LE.SR (QRel D D' R R' (fun t k k' => ra a' t k k')) z z'
  | _, _, .glue C ψ, q, h, h', x, y => Loc q (fun s k => ∀ m : C.C s (K.trans k h'),
      relQuot D R ra (ψ s (K.trans k h') m) s (K.trans k h) (K.refl s) (rs x k) (y s k m))

/-- The relation of a glued code with a code, from the relations of the codes of its family. With a code that is not
glued, every component is related to the restriction of the other element. With a glued code, the components at a
stage and at a later stage are related, in both directions. -/
def relGlue {p : K.P} {C : Cover K p} {L : ∀ q (h : K.le q p), C.C q h → ∀ s, K.le s q → Type (max v u)}
    (rφ : (q : K.P) → (h : K.le q p) → (m : C.C q h) → {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} →
      Cd Bs p' L' → (s : K.P) → (k : K.le s q) → (k' : K.le s p') → Sec.{v, u} (L q h m) s k →
      Sec.{v, u} L' s k' → Prop) :
    {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (q : K.P) → (h : K.le q p) →
      (h' : K.le q p') → Sec.{v, u} (fun q h => (m : C.C q h) → Sec.{v, u} (L q h m) q (K.refl q)) q h →
      Sec.{v, u} L' q h' → Prop
  | _, _, .base t', q, h, h', x, y => Loc q (fun s k => ∀ m : C.C s (K.trans k h),
      rφ s (K.trans k h) m (.base t') s (K.refl s) (K.trans k h') (x s k m) (rs y k))
  | _, _, .pi D' a' b', q, h, h', x, y => Loc q (fun s k => ∀ m : C.C s (K.trans k h),
      rφ s (K.trans k h) m (.pi D' a' b') s (K.refl s) (K.trans k h') (x s k m) (rs y k))
  | _, _, .sigma D' a' b', q, h, h', x, y => Loc q (fun s k => ∀ m : C.C s (K.trans k h),
      rφ s (K.trans k h) m (.sigma D' a' b') s (K.refl s) (K.trans k h') (x s k m) (rs y k))
  | _, _, .prf G', q, h, h', x, y => Loc q (fun s k => ∀ m : C.C s (K.trans k h),
      rφ s (K.trans k h) m (.prf G') s (K.refl s) (K.trans k h') (x s k m) (rs y k))
  | _, _, .w D' a' b' E', q, h, h', x, y => Loc q (fun s k => ∀ m : C.C s (K.trans k h),
      rφ s (K.trans k h) m (.w D' a' b' E') s (K.refl s) (K.trans k h') (x s k m) (rs y k))
  | _, _, .quot D' a' R', q, h, h', x, y => Loc q (fun s k => ∀ m : C.C s (K.trans k h),
      rφ s (K.trans k h) m (.quot D' a' R') s (K.refl s) (K.trans k h') (x s k m) (rs y k))
  | _, _, .glue C' ψ, q, h, h', x, y => Loc q (fun s k => ∀ t (kt : K.le t s),
      (∀ (m : C.C s (K.trans k h)) (m' : C'.C t (K.trans kt (K.trans k h'))),
        rφ s (K.trans k h) m (ψ t _ m') t kt (K.refl t) (rs (x s k m) kt) (y t (K.trans kt k) m')) ∧
      (∀ (m : C.C t (K.trans kt (K.trans k h))) (m' : C'.C s (K.trans k h')),
        rφ t (K.trans kt (K.trans k h)) m (ψ s _ m') t (K.refl t) kt (x t (K.trans kt k) m)
          (rs (y s k m') kt)))

/-- The heterogeneous relation, at a stage `q` below the stages of both codes, of an element of `a` and an element of
`b`: by recursion on `a` and then on `b`. -/
def rel : {p : K.P} → {L : ∀ q, K.le q p → Type (max v u)} → Cd Bs p L → {p' : K.P} →
    {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (q : K.P) → (h : K.le q p) → (h' : K.le q p') →
    Sec.{v, u} L q h → Sec.{v, u} L' q h' → Prop
  | _, _, .base t, _, _, c => relBase t c
  | _, _, .pi _ a b, _, _, c => relPi (fun a' => rel a a') (fun q h x d {_ _} c' => rel (b q h x d) c') c
  | _, _, .sigma _ a b, _, _, c => relSigma (fun a' => rel a a') (fun q h x d {_ _} c' => rel (b q h x d) c') c
  | _, _, .prf G, _, _, c => relPrf G c
  | _, _, .w _ a b _, _, _, c => relW (fun a' => rel a a') (fun q h x d {_ _} c' => rel (b q h x d) c') c
  | _, _, .quot D a R, _, _, c => relQuot D R (fun a' => rel a a') c
  | _, _, .glue _ φ, _, _, c => relGlue (fun q h m {_ _} c' => rel (φ q h m) c') c

/-! ## The equality of codes -/

/-- The equality of a base code with a code. -/
def eqBase {p : K.P} (t : Bs.T p) : {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' →
    (q : K.P) → (h : K.le q p) → (h' : K.le q p') → Prop
  | _, _, .base t', q, h, h' => Bs.e t t' q h h'
  | _, _, .pi _ _ _, q, _, _ => Bot q
  | _, _, .sigma _ _ _, q, _, _ => Bot q
  | _, _, .prf _, q, _, _ => Bot q
  | _, _, .w _ _ _ _, q, _, _ => Bot q
  | _, _, .quot _ _ _, q, _, _ => Bot q
  | _, _, .glue C ψ, q, h, h' => Loc q (fun s k => ∀ m : C.C s (K.trans k h'),
      eqBase t (ψ s (K.trans k h') m) s (K.trans k h) (K.refl s))

/-- The equality of a code of proofs with a code. Two codes of proofs are equal at `q` when the two propositions are
equivalent on a cover of `q`. -/
def eqPrf {p : K.P} (G : ∀ q, K.le q p → Prop) : {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} →
    Cd Bs p' L' → (q : K.P) → (h : K.le q p) → (h' : K.le q p') → Prop
  | _, _, .base _, q, _, _ => Bot q
  | _, _, .pi _ _ _, q, _, _ => Bot q
  | _, _, .sigma _ _ _, q, _, _ => Bot q
  | _, _, .prf G', q, h, h' => Loc q (fun s k => (G s (K.trans k h) ↔ G' s (K.trans k h')))
  | _, _, .w _ _ _ _, q, _, _ => Bot q
  | _, _, .quot _ _ _, q, _, _ => Bot q
  | _, _, .glue C ψ, q, h, h' => Loc q (fun s k => ∀ m : C.C s (K.trans k h'),
      eqPrf G (ψ s (K.trans k h') m) s (K.trans k h) (K.refl s))

/-- The equality of two products or two sums at `q`, from the relation and the equality of the domains and the
equality of the codes of the families: on a cover of `q`, the domains are equal, the codes of the families at a stage
and at a later stage are equal at related arguments, in both directions, and every element of each domain is related,
on a cover, to an element of the other. -/
def EqBody {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
    (D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop) (D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop)
    (r : (q : K.P) → (h : K.le q p) → (h' : K.le q p') → Sec.{v, u} L q h → Sec.{v, u} L' q h' → Prop)
    (e : (q : K.P) → K.le q p → K.le q p' → Prop)
    (eb : (s : K.P) → (hs : K.le s p) → (x : Sec.{v, u} L s hs) → D s hs x → (s' : K.P) → (hs' : K.le s' p') →
      (x' : Sec.{v, u} L' s' hs') → D' s' hs' x' → (t : K.P) → K.le t s → K.le t s' → Prop)
    (q : K.P) (h : K.le q p) (h' : K.le q p') : Prop :=
  Loc q (fun s k => e s (K.trans k h) (K.trans k h') ∧
    (∀ t (kt : K.le t s),
      (∀ (x : Sec.{v, u} L s (K.trans k h)) (x' : Sec.{v, u} L' t (K.trans kt (K.trans k h')))
          (d : D s _ x) (d' : D' t _ x'),
        r t (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h')) (rs x kt) x' →
        eb s _ x d t _ x' d' t kt (K.refl t)) ∧
      (∀ (x : Sec.{v, u} L t (K.trans kt (K.trans k h))) (x' : Sec.{v, u} L' s (K.trans k h'))
          (d : D t _ x) (d' : D' s _ x'),
        r t (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h')) x (rs x' kt) →
        eb t _ x d s _ x' d' t (K.refl t) kt)) ∧
    (∀ (x : Sec.{v, u} L s (K.trans k h)), D s _ x → Loc s (fun t kt =>
      ∃ x' : Sec.{v, u} L' t (K.trans kt (K.trans k h')), D' t _ x' ∧
        r t (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h')) (rs x kt) x')) ∧
    (∀ (x' : Sec.{v, u} L' s (K.trans k h')), D' s _ x' → Loc s (fun t kt =>
      ∃ x : Sec.{v, u} L t (K.trans kt (K.trans k h)), D t _ x ∧
        r t (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h')) x (rs x' kt))))

section Dep

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} (D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop)
  (ra : {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (q : K.P) → (h : K.le q p) →
    (h' : K.le q p') → Sec.{v, u} L q h → Sec.{v, u} L' q h' → Prop)
  (ea : {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (q : K.P) → K.le q p →
    K.le q p' → Prop)
  (eb : (q : K.P) → (h : K.le q p) → (x : Sec.{v, u} L q h) → D q h x → {p' : K.P} →
    {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (s : K.P) → K.le s q → K.le s p' → Prop)

/-- The equality of a product with a code. -/
def eqPi : {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (q : K.P) → (h : K.le q p) →
    (h' : K.le q p') → Prop
  | _, _, .base _, q, _, _ => Bot q
  | _, _, .pi D' a' b', q, h, h' =>
    EqBody D D' (ra a') (ea a') (fun s hs x d s' hs' x' d' t k k' => eb s hs x d (b' s' hs' x' d') t k k') q h h'
  | _, _, .sigma _ _ _, q, _, _ => Bot q
  | _, _, .prf _, q, _, _ => Bot q
  | _, _, .w _ _ _ _, q, _, _ => Bot q
  | _, _, .quot _ _ _, q, _, _ => Bot q
  | _, _, .glue C ψ, q, h, h' => Loc q (fun s k => ∀ m : C.C s (K.trans k h'),
      eqPi (ψ s (K.trans k h') m) s (K.trans k h) (K.refl s))

/-- The equality of a sum with a code. -/
def eqSigma : {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (q : K.P) → (h : K.le q p) →
    (h' : K.le q p') → Prop
  | _, _, .base _, q, _, _ => Bot q
  | _, _, .pi _ _ _, q, _, _ => Bot q
  | _, _, .sigma D' a' b', q, h, h' =>
    EqBody D D' (ra a') (ea a') (fun s hs x d s' hs' x' d' t k k' => eb s hs x d (b' s' hs' x' d') t k k') q h h'
  | _, _, .prf _, q, _, _ => Bot q
  | _, _, .w _ _ _ _, q, _, _ => Bot q
  | _, _, .quot _ _ _, q, _, _ => Bot q
  | _, _, .glue C ψ, q, h, h' => Loc q (fun s k => ∀ m : C.C s (K.trans k h'),
      eqSigma (ψ s (K.trans k h') m) s (K.trans k h) (K.refl s))

/-- The equality of a W-type with a code, from the relations and the equalities of its components. -/
def eqW {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
    (E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
      Sec.{v, u} (M q h x d) s k → Prop)
    (rb : (q : K.P) → (h : K.le q p) → (x : Sec.{v, u} L q h) → (d : D q h x) → {p' : K.P} →
      {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (s : K.P) → (k : K.le s q) → (k' : K.le s p') →
      Sec.{v, u} (M q h x d) s k → Sec.{v, u} L' s k' → Prop) :
    {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (q : K.P) → (h : K.le q p) →
    (h' : K.le q p') → Prop
  | _, _, .base _, q, _, _ => Bot q
  | _, _, .pi _ _ _, q, _, _ => Bot q
  | _, _, .sigma _ _ _, q, _, _ => Bot q
  | _, _, .prf _, q, _, _ => Bot q
  | _, _, .w D' a' b' E', q, h, h' =>
    EqBodyW D D' E E' (fun t k k' => ra a' t k k') (fun t k k' => ea a' t k k')
      (fun s hs x d s' hs' x' d' t k k' => eb s hs x d (b' s' hs' x' d') t k k')
      (fun s hs x d s' hs' x' d' t k k' => rb s hs x d (b' s' hs' x' d') t k k') q h h'
  | _, _, .quot _ _ _, q, _, _ => Bot q
  | _, _, .glue C ψ, q, h, h' => Loc q (fun s k => ∀ m : C.C s (K.trans k h'),
      eqW E rb (ψ s (K.trans k h') m) s (K.trans k h) (K.refl s))

/-- The equality of a quotient with a code, from the relation and the equality of the underlying code. -/
def eqQuot (R : ∀ q (h : K.le q p), Sec.{v, u} L q h → Sec.{v, u} L q h → Prop) :
    {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (q : K.P) → (h : K.le q p) →
    (h' : K.le q p') → Prop
  | _, _, .base _, q, _, _ => Bot q
  | _, _, .pi _ _ _, q, _, _ => Bot q
  | _, _, .sigma _ _ _, q, _, _ => Bot q
  | _, _, .prf _, q, _, _ => Bot q
  | _, _, .w _ _ _ _, q, _, _ => Bot q
  | _, _, .quot D' a' R', q, h, h' =>
    EqBodyQ D D' R R' (fun t k k' => ra a' t k k') (fun t k k' => ea a' t k k') q h h'
  | _, _, .glue C ψ, q, h, h' => Loc q (fun s k => ∀ m : C.C s (K.trans k h'),
      eqQuot R (ψ s (K.trans k h') m) s (K.trans k h) (K.refl s))

end Dep

/-- The equality of a glued code with a code, from the equalities of the codes of its family. -/
def eqGlue {p : K.P} {C : Cover K p}
    (eφ : (q : K.P) → (h : K.le q p) → C.C q h → {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} →
      Cd Bs p' L' → (s : K.P) → K.le s q → K.le s p' → Prop) :
    {p' : K.P} → {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (q : K.P) → (h : K.le q p) →
      (h' : K.le q p') → Prop
  | _, _, .base t', q, h, h' => Loc q (fun s k => ∀ m : C.C s (K.trans k h),
      eφ s (K.trans k h) m (.base t') s (K.refl s) (K.trans k h'))
  | _, _, .pi D' a' b', q, h, h' => Loc q (fun s k => ∀ m : C.C s (K.trans k h),
      eφ s (K.trans k h) m (.pi D' a' b') s (K.refl s) (K.trans k h'))
  | _, _, .sigma D' a' b', q, h, h' => Loc q (fun s k => ∀ m : C.C s (K.trans k h),
      eφ s (K.trans k h) m (.sigma D' a' b') s (K.refl s) (K.trans k h'))
  | _, _, .prf G', q, h, h' => Loc q (fun s k => ∀ m : C.C s (K.trans k h),
      eφ s (K.trans k h) m (.prf G') s (K.refl s) (K.trans k h'))
  | _, _, .w D' a' b' E', q, h, h' => Loc q (fun s k => ∀ m : C.C s (K.trans k h),
      eφ s (K.trans k h) m (.w D' a' b' E') s (K.refl s) (K.trans k h'))
  | _, _, .quot D' a' R', q, h, h' => Loc q (fun s k => ∀ m : C.C s (K.trans k h),
      eφ s (K.trans k h) m (.quot D' a' R') s (K.refl s) (K.trans k h'))
  | _, _, .glue C' ψ, q, h, h' => Loc q (fun s k => ∀ t (kt : K.le t s),
      (∀ (m : C.C s (K.trans k h)) (m' : C'.C t (K.trans kt (K.trans k h'))),
        eφ s (K.trans k h) m (ψ t _ m') t kt (K.refl t)) ∧
      (∀ (m : C.C t (K.trans kt (K.trans k h))) (m' : C'.C s (K.trans k h')),
        eφ t (K.trans kt (K.trans k h)) m (ψ s _ m') t (K.refl t) kt))

/-- The equality of codes at a stage `q` below the stages of both codes: by recursion on the first code and then on
the second. -/
def eq : {p : K.P} → {L : ∀ q, K.le q p → Type (max v u)} → Cd Bs p L → {p' : K.P} →
    {L' : ∀ q, K.le q p' → Type (max v u)} → Cd Bs p' L' → (q : K.P) → K.le q p → K.le q p' → Prop
  | _, _, .base t, _, _, c => eqBase t c
  | _, _, .pi D a b, _, _, c =>
    eqPi D (fun a' => rel a a') (fun a' => eq a a') (fun q h x d {_ _} c' => eq (b q h x d) c') c
  | _, _, .sigma D a b, _, _, c =>
    eqSigma D (fun a' => rel a a') (fun a' => eq a a') (fun q h x d {_ _} c' => eq (b q h x d) c') c
  | _, _, .prf G, _, _, c => eqPrf G c
  | _, _, .w D a b E, _, _, c =>
    eqW D (fun a' => rel a a') (fun a' => eq a a') (fun q h x d {_ _} c' => eq (b q h x d) c') E
      (fun q h x d {_ _} c' => rel (b q h x d) c') c
  | _, _, .quot D a R, _, _, c => eqQuot D (fun a' => rel a a') (fun a' => eq a a') R c
  | _, _, .glue _ φ, _, _, c => eqGlue (fun q h m {_ _} c' => eq (φ q h m) c') c

/-! ## Restriction and local character

The relations constrain a raw element or a code only on a cover. The codes of the universe are the codes that satisfy
the predicate `Cd.Ok` of `Sheaf/Glue/Cast.lean`, whose coherence clauses hold at every stage. -/

section Mono

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}

/-- The relation is stable under restriction. -/
theorem rel_mono (a : Cd Bs p L) (b : Cd Bs p' L') : ∀ (q : K.P) (h : K.le q p) (h' : K.le q p') x y,
    rel a b q h h' x y → ∀ s (k : K.le s q), rel a b s (K.trans k h) (K.trans k h') (rs x k) (rs y k) := by
  cases a <;> cases b <;> first
    | exact fun q h h' x y H s k => Bs.r_mono H s k
    | exact fun q h h' x y H s k => Loc.res H s k

/-- The relation has local character: it is a closed sieve. -/
theorem rel_loc (a : Cd Bs p L) (b : Cd Bs p' L') : ∀ (q : K.P) (h : K.le q p) (h' : K.le q p') x y,
    Loc q (fun s k => rel a b s (K.trans k h) (K.trans k h') (rs x k) (rs y k)) → rel a b q h h' x y := by
  cases a <;> cases b <;> first
    | exact fun q h h' x y H => Bs.r_loc H
    | exact fun q h h' x y H => Loc.join H

/-- The equality of codes is stable under restriction. -/
theorem eq_mono (a : Cd Bs p L) (b : Cd Bs p' L') : ∀ (q : K.P) (h : K.le q p) (h' : K.le q p'),
    eq a b q h h' → ∀ s (k : K.le s q), eq a b s (K.trans k h) (K.trans k h') := by
  cases a <;> cases b <;> first
    | exact fun q h h' H s k => Bs.e_mono H s k
    | exact fun q h h' H s k => Loc.res H s k

/-- The equality of codes has local character: the universe is separated. -/
theorem eq_loc (a : Cd Bs p L) (b : Cd Bs p' L') : ∀ (q : K.P) (h : K.le q p) (h' : K.le q p'),
    Loc q (fun s k => eq a b s (K.trans k h) (K.trans k h')) → eq a b q h h' := by
  cases a <;> cases b <;> first
    | exact fun q h h' H => Bs.e_loc H
    | exact fun q h h' H => Loc.join H

end Mono

/-! ## Symmetry -/

theorem rel_symm_iff {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} (a : Cd Bs p L) :
    ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b : Cd Bs p' L') (q : K.P) (h : K.le q p)
      (h' : K.le q p') x y, rel a b q h h' x y ↔ rel b a q h' h y x := by
  induction a with
  | base t =>
    intro p' L' b
    induction b with
    | base t' => exact fun q h h' x y => ⟨Bs.r_symm, Bs.r_symm⟩
    | pi D' a' b' _ _ => exact fun q h h' x y => Iff.rfl
    | sigma D' a' b' _ _ => exact fun q h h' x y => Iff.rfl
    | prf G' => exact fun q h h' x y => Iff.rfl
    | w D' a' b' E' _ _ => exact fun q h h' x y => Iff.rfl
    | quot D' a' R' _ => exact fun q h h' x y => Iff.rfl
    | glue C' ψ ih =>
      exact fun q h h' x y => ⟨Loc.mono fun s k H m => (ih s _ m s _ _ _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m s _ _ _ _).2 (H m)⟩
  | pi D a₁ b₁ iha ihb =>
    intro p' L' c
    induction c with
    | base t' => exact fun q h h' x y => Iff.rfl
    | pi D' a' b' _ _ =>
      exact fun q h h' f g =>
        ⟨Loc.mono fun s k H t kt =>
          ⟨fun x x' d d' r => (ihb _ _ _ _ _ _ _ _ _ _).1 ((H t kt).2 x' x d' d ((iha _ _ _ _ _ _).2 r)),
            fun x x' d d' r => (ihb _ _ _ _ _ _ _ _ _ _).1 ((H t kt).1 x' x d' d ((iha _ _ _ _ _ _).2 r))⟩,
        Loc.mono fun s k H t kt =>
          ⟨fun x x' d d' r => (ihb _ _ _ _ _ _ _ _ _ _).2 ((H t kt).2 x' x d' d ((iha _ _ _ _ _ _).1 r)),
            fun x x' d d' r => (ihb _ _ _ _ _ _ _ _ _ _).2 ((H t kt).1 x' x d' d ((iha _ _ _ _ _ _).1 r))⟩⟩
    | sigma D' a' b' _ _ => exact fun q h h' x y => Iff.rfl
    | prf G' => exact fun q h h' x y => Iff.rfl
    | w D' a' b' E' _ _ => exact fun q h h' x y => Iff.rfl
    | quot D' a' R' _ => exact fun q h h' x y => Iff.rfl
    | glue C' ψ ih =>
      exact fun q h h' x y => ⟨Loc.mono fun s k H m => (ih s _ m s _ _ _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m s _ _ _ _).2 (H m)⟩
  | sigma D a₁ b₁ iha ihb =>
    intro p' L' c
    induction c with
    | base t' => exact fun q h h' x y => Iff.rfl
    | pi D' a' b' _ _ => exact fun q h h' x y => Iff.rfl
    | sigma D' a' b' _ _ =>
      exact fun q h h' z z' =>
        ⟨Loc.mono fun s k H t kt =>
          ⟨⟨(iha _ _ _ _ _ _).1 (H t kt).2.1, (ihb _ _ _ _ _ _ _ _ _ _).1 (H t kt).2.2⟩,
            ⟨(iha _ _ _ _ _ _).1 (H t kt).1.1, (ihb _ _ _ _ _ _ _ _ _ _).1 (H t kt).1.2⟩⟩,
        Loc.mono fun s k H t kt =>
          ⟨⟨(iha _ _ _ _ _ _).2 (H t kt).2.1, (ihb _ _ _ _ _ _ _ _ _ _).2 (H t kt).2.2⟩,
            ⟨(iha _ _ _ _ _ _).2 (H t kt).1.1, (ihb _ _ _ _ _ _ _ _ _ _).2 (H t kt).1.2⟩⟩⟩
    | prf G' => exact fun q h h' x y => Iff.rfl
    | w D' a' b' E' _ _ => exact fun q h h' x y => Iff.rfl
    | quot D' a' R' _ => exact fun q h h' x y => Iff.rfl
    | glue C' ψ ih =>
      exact fun q h h' x y => ⟨Loc.mono fun s k H m => (ih s _ m s _ _ _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m s _ _ _ _).2 (H m)⟩
  | prf G =>
    intro p' L' c
    induction c with
    | base t' => exact fun q h h' x y => Iff.rfl
    | pi D' a' b' _ _ => exact fun q h h' x y => Iff.rfl
    | sigma D' a' b' _ _ => exact fun q h h' x y => Iff.rfl
    | prf G' =>
      exact fun q h h' x y => ⟨Loc.mono fun s k H => ⟨H.2, H.1⟩, Loc.mono fun s k H => ⟨H.2, H.1⟩⟩
    | w D' a' b' E' _ _ => exact fun q h h' x y => Iff.rfl
    | quot D' a' R' _ => exact fun q h h' x y => Iff.rfl
    | glue C' ψ ih =>
      exact fun q h h' x y => ⟨Loc.mono fun s k H m => (ih s _ m s _ _ _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m s _ _ _ _).2 (H m)⟩
  | w D a₁ b₁ E iha ihb =>
    intro p' L' c
    induction c with
    | base t' => exact fun q h h' x y => Iff.rfl
    | pi D' a' b' _ _ => exact fun q h h' x y => Iff.rfl
    | sigma D' a' b' _ _ => exact fun q h h' x y => Iff.rfl
    | prf G' => exact fun q h h' x y => Iff.rfl
    | w D' a' b' E' _ _ =>
      exact fun q h h' z z' =>
        ⟨fun H => SR_imp (fun t k k' x x' r => (iha a' t k' k x' x).1 r)
            (fun s' hs' x' d' s hs x d t k' k y' y r => (ihb s hs x d (b' s' hs' x' d') t k k' y y').2 r)
            (SR_conv _ _ H),
          fun H => SR_imp (fun t k k' x x' r => (iha a' t k k' x x').2 r)
            (fun s hs x d s' hs' x' d' t k k' y y' r => (ihb s hs x d (b' s' hs' x' d') t k k' y y').1 r)
            (SR_conv _ _ H)⟩
    | quot D' a' R' _ => exact fun q h h' x y => Iff.rfl
    | glue C' ψ ih =>
      exact fun q h h' x y => ⟨Loc.mono fun s k H m => (ih s _ m s _ _ _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m s _ _ _ _).2 (H m)⟩
  | quot D a₁ R iha =>
    intro p' L' c
    induction c with
    | base t' => exact fun q h h' x y => Iff.rfl
    | pi D' a' b' _ _ => exact fun q h h' x y => Iff.rfl
    | sigma D' a' b' _ _ => exact fun q h h' x y => Iff.rfl
    | prf G' => exact fun q h h' x y => Iff.rfl
    | w D' a' b' E' _ _ => exact fun q h h' x y => Iff.rfl
    | quot D' a' R' _ =>
      exact fun q h h' z z' =>
        ⟨fun H => SR_mono_rel (fun t k' k _ _ ⟨v, v', c, d, d', r, c'⟩ =>
            ⟨v', v, c', d', d, (iha a' t k k' v v').1 r, c⟩) ((LE.SR_symm z z').1 H),
          fun H => SR_mono_rel (fun t k k' _ _ ⟨v', v, c', d', d, r, c⟩ =>
            ⟨v, v', c, d, d', (iha a' t k k' v v').2 r, c'⟩) ((LE.SR_symm z' z).1 H)⟩
    | glue C' ψ ih =>
      exact fun q h h' x y => ⟨Loc.mono fun s k H m => (ih s _ m s _ _ _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m s _ _ _ _).2 (H m)⟩
  | glue C φ ih =>
    intro p' L' c
    cases c with
    | prf G' =>
      exact fun q h h' x y => ⟨Loc.mono fun s k H m => (ih s _ m _ s _ _ _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m _ s _ _ _ _).2 (H m)⟩
    | quot D' a' R' =>
      exact fun q h h' x y => ⟨Loc.mono fun s k H m => (ih s _ m _ s _ _ _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m _ s _ _ _ _).2 (H m)⟩
    | w D' a' b' E' =>
      exact fun q h h' x y => ⟨Loc.mono fun s k H m => (ih s _ m _ s _ _ _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m _ s _ _ _ _).2 (H m)⟩
    | base t' =>
      exact fun q h h' x y => ⟨Loc.mono fun s k H m => (ih s _ m _ s _ _ _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m _ s _ _ _ _).2 (H m)⟩
    | pi D' a' b' =>
      exact fun q h h' x y => ⟨Loc.mono fun s k H m => (ih s _ m _ s _ _ _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m _ s _ _ _ _).2 (H m)⟩
    | sigma D' a' b' =>
      exact fun q h h' x y => ⟨Loc.mono fun s k H m => (ih s _ m _ s _ _ _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m _ s _ _ _ _).2 (H m)⟩
    | glue C' ψ =>
      exact fun q h h' x y =>
        ⟨Loc.mono fun s k H t kt =>
          ⟨fun m m' => (ih _ _ m' _ _ _ _ _ _).1 ((H t kt).2 m' m),
            fun m m' => (ih _ _ m' _ _ _ _ _ _).1 ((H t kt).1 m' m)⟩,
        Loc.mono fun s k H t kt =>
          ⟨fun m m' => (ih _ _ m _ _ _ _ _ _).2 ((H t kt).2 m' m),
            fun m m' => (ih _ _ m _ _ _ _ _ _).2 ((H t kt).1 m' m)⟩⟩

/-! ## The pieces of a code

A code that is not glued has one piece at every stage, itself. The pieces of a glued code at a stage are the codes of
its family there. Both relations are determined by the pieces of the two codes, in one form for all formers. -/

/-- A piece of a code at the stage `s`: a code at a stage above `s` and the map on raw elements. -/
structure Piece (Bs : Base.{v, u} K) {p : K.P} (L : ∀ q, K.le q p → Type (max v u)) (s : K.P)
    (ks : K.le s p) : Type (max v u + 1) where
  st : K.P
  le : K.le s st
  PL : ∀ q, K.le q st → Type (max v u)
  cd : Cd Bs st PL
  el : Sec.{v, u} L s ks → Sec.{v, u} PL s le

/-- The indices of the pieces of a code at a stage. -/
def Pc : {p : K.P} → {L : ∀ q, K.le q p → Type (max v u)} → Cd Bs p L → (s : K.P) → K.le s p → Type v
  | _, _, .base _, _, _ => PUnit
  | _, _, .pi _ _ _, _, _ => PUnit
  | _, _, .sigma _ _ _, _, _ => PUnit
  | _, _, .prf _, _, _ => PUnit
  | _, _, .w _ _ _ _, _, _ => PUnit
  | _, _, .quot _ _ _, _, _ => PUnit
  | _, _, .glue C _, s, ks => C.C s ks

/-- The pieces of a code at a stage. -/
def piece : {p : K.P} → {L : ∀ q, K.le q p → Type (max v u)} → (a : Cd Bs p L) → (s : K.P) →
    (ks : K.le s p) → Pc a s ks → Piece Bs L s ks
  | p, _, .base t, _, ks, _ => ⟨p, ks, _, .base t, fun x => x⟩
  | p, _, .pi D a b, _, ks, _ => ⟨p, ks, _, .pi D a b, fun x => x⟩
  | p, _, .sigma D a b, _, ks, _ => ⟨p, ks, _, .sigma D a b, fun x => x⟩
  | p, _, .prf G, _, ks, _ => ⟨p, ks, _, .prf G, fun x => x⟩
  | p, _, .w D a b E, _, ks, _ => ⟨p, ks, _, .w D a b E, fun x => x⟩
  | p, _, .quot D a R, _, ks, _ => ⟨p, ks, _, .quot D a R, fun x => x⟩
  | _, _, .glue _ φ, s, ks, m => ⟨s, K.refl s, _, φ s ks m, fun x => x s (K.refl s) m⟩

/-- Every code has a piece on a cover. -/
theorem pieces_cover {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} (a : Cd Bs p L) (q : K.P)
    (h : K.le q p) : Loc q (fun s k => Nonempty (Pc a s (K.trans k h))) := by
  cases a with
  | base t => exact Loc.unit fun _ _ => ⟨⟨⟩⟩
  | pi D a b => exact Loc.unit fun _ _ => ⟨⟨⟩⟩
  | sigma D a b => exact Loc.unit fun _ _ => ⟨⟨⟩⟩
  | prf G => exact Loc.unit fun _ _ => ⟨⟨⟩⟩
  | w D a b E => exact Loc.unit fun _ _ => ⟨⟨⟩⟩
  | quot D a R => exact Loc.unit fun _ _ => ⟨⟨⟩⟩
  | glue C φ => exact Loc.cover C h

section Pieces

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}

/-- The relation of elements through the pieces of the two codes. -/
theorem rel_pieces (a : Cd Bs p L) (b : Cd Bs p' L') (q : K.P) (h : K.le q p) (h' : K.le q p') (x y) :
    rel a b q h h' x y ↔ Loc q (fun s k => ∀ t (kt : K.le t s),
      (∀ (α : Pc a s (K.trans k h)) (β : Pc b t (K.trans kt (K.trans k h'))),
        rel (piece a s _ α).cd (piece b t _ β).cd t (K.trans kt (piece a s _ α).le) (piece b t _ β).le
          (rs ((piece a s _ α).el (rs x k)) kt) ((piece b t _ β).el (rs y (K.trans kt k)))) ∧
      (∀ (α : Pc a t (K.trans kt (K.trans k h))) (β : Pc b s (K.trans k h')),
        rel (piece a t _ α).cd (piece b s _ β).cd t (piece a t _ α).le (K.trans kt (piece b s _ β).le)
          ((piece a t _ α).el (rs x (K.trans kt k))) (rs ((piece b s _ β).el (rs y k)) kt))) := by
  cases a <;> cases b <;> first
    | exact Iff.rfl
    | exact ⟨fun H => Loc.unit fun s k t kt =>
          ⟨fun _ _ => rel_mono _ _ _ _ _ _ _ H t (K.trans kt k),
            fun _ _ => rel_mono _ _ _ _ _ _ _ H t (K.trans kt k)⟩,
        fun H => rel_loc _ _ q h h' x y (Loc.mono (fun s k Hs => (Hs s (K.refl s)).1 ⟨⟩ ⟨⟩) H)⟩
    | exact ⟨fun H => Loc.mono (fun s k Hs t kt =>
          ⟨fun m _ => rel_mono _ _ _ _ _ _ _ (Hs s (K.refl s) m) t kt, fun m _ => Hs t kt m⟩) (Loc.her H),
        fun H => Loc.mono (fun s k Hs m => (Hs s (K.refl s)).1 m ⟨⟩) H⟩
    | exact ⟨fun H => Loc.mono (fun s k Hs t kt =>
          ⟨fun _ m => Hs t kt m, fun α m => rel_mono (piece _ t _ α).cd (piece _ s _ m).cd s _ _ _ _
            (Hs s (K.refl s) m) t kt⟩) (Loc.her H),
        fun H => Loc.mono (fun s k Hs m => (Hs s (K.refl s)).1 ⟨⟩ m) H⟩

/-- The equality of codes through the pieces of the two codes. -/
theorem eq_pieces (a : Cd Bs p L) (b : Cd Bs p' L') (q : K.P) (h : K.le q p) (h' : K.le q p') :
    eq a b q h h' ↔ Loc q (fun s k => ∀ t (kt : K.le t s),
      (∀ (α : Pc a s (K.trans k h)) (β : Pc b t (K.trans kt (K.trans k h'))),
        eq (piece a s _ α).cd (piece b t _ β).cd t (K.trans kt (piece a s _ α).le) (piece b t _ β).le) ∧
      (∀ (α : Pc a t (K.trans kt (K.trans k h))) (β : Pc b s (K.trans k h')),
        eq (piece a t _ α).cd (piece b s _ β).cd t (piece a t _ α).le (K.trans kt (piece b s _ β).le))) := by
  cases a <;> cases b <;> first
    | exact Iff.rfl
    | exact ⟨fun H => Loc.unit fun s k t kt =>
          ⟨fun _ _ => eq_mono _ _ _ _ _ H t (K.trans kt k), fun _ _ => eq_mono _ _ _ _ _ H t (K.trans kt k)⟩,
        fun H => eq_loc _ _ q h h' (Loc.mono (fun s k Hs => (Hs s (K.refl s)).1 ⟨⟩ ⟨⟩) H)⟩
    | exact ⟨fun H => Loc.mono (fun s k Hs t kt =>
          ⟨fun m _ => eq_mono _ _ _ _ _ (Hs s (K.refl s) m) t kt, fun m _ => Hs t kt m⟩) (Loc.her H),
        fun H => Loc.mono (fun s k Hs m => (Hs s (K.refl s)).1 m ⟨⟩) H⟩
    | exact ⟨fun H => Loc.mono (fun s k Hs t kt =>
          ⟨fun _ m => Hs t kt m, fun _ m => eq_mono _ _ _ _ _ (Hs s (K.refl s) m) t kt⟩) (Loc.her H),
        fun H => Loc.mono (fun s k Hs m => (Hs s (K.refl s)).1 ⟨⟩ m) H⟩

end Pieces

/-! ## Symmetry of the equality of codes -/

/-- The body of the equality of two products or two sums is symmetric when its components are. -/
theorem EqBody.symm {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
    {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop} {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
    {r : (q : K.P) → (h : K.le q p) → (h' : K.le q p') → Sec.{v, u} L q h → Sec.{v, u} L' q h' → Prop}
    {r' : (q : K.P) → (h' : K.le q p') → (h : K.le q p) → Sec.{v, u} L' q h' → Sec.{v, u} L q h → Prop}
    {e : (q : K.P) → K.le q p → K.le q p' → Prop} {e' : (q : K.P) → K.le q p' → K.le q p → Prop}
    {eb : (s : K.P) → (hs : K.le s p) → (x : Sec.{v, u} L s hs) → D s hs x → (s' : K.P) → (hs' : K.le s' p') →
      (x' : Sec.{v, u} L' s' hs') → D' s' hs' x' → (t : K.P) → K.le t s → K.le t s' → Prop}
    {eb' : (s' : K.P) → (hs' : K.le s' p') → (x' : Sec.{v, u} L' s' hs') → D' s' hs' x' → (s : K.P) →
      (hs : K.le s p) → (x : Sec.{v, u} L s hs) → D s hs x → (t : K.P) → K.le t s' → K.le t s → Prop}
    (hr : ∀ q h h' x x', r q h h' x x' ↔ r' q h' h x' x) (he : ∀ q h h', e q h h' → e' q h' h)
    (hb : ∀ s hs x d s' hs' x' d' t k k', eb s hs x d s' hs' x' d' t k k' → eb' s' hs' x' d' s hs x d t k' k)
    {q : K.P} {h : K.le q p} {h' : K.le q p'} (H : EqBody D D' r e eb q h h') : EqBody D' D r' e' eb' q h' h :=
  Loc.mono (fun _ _ H =>
    ⟨he _ _ _ H.1,
      fun t kt =>
        ⟨fun x' x d' d rr => hb _ _ _ _ _ _ _ _ _ _ _ ((H.2.1 t kt).2 x x' d d' ((hr _ _ _ _ _).2 rr)),
          fun x' x d' d rr => hb _ _ _ _ _ _ _ _ _ _ _ ((H.2.1 t kt).1 x x' d d' ((hr _ _ _ _ _).2 rr))⟩,
      fun x' d' => Loc.mono (fun _ _ ⟨x, d, rr⟩ => ⟨x, d, (hr _ _ _ _ _).1 rr⟩) (H.2.2.2 x' d'),
      fun x d => Loc.mono (fun _ _ ⟨x', d', rr⟩ => ⟨x', d', (hr _ _ _ _ _).1 rr⟩) (H.2.2.1 x d)⟩) H

/-- The equality of codes is symmetric. -/
theorem eq_symm_iff {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} (a : Cd Bs p L) :
    ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b : Cd Bs p' L') (q : K.P) (h : K.le q p)
      (h' : K.le q p'), eq a b q h h' ↔ eq b a q h' h := by
  induction a with
  | base t =>
    intro p' L' b
    induction b with
    | base t' => exact fun q h h' => ⟨Bs.e_symm, Bs.e_symm⟩
    | pi D' a' b' _ _ => exact fun q h h' => Iff.rfl
    | sigma D' a' b' _ _ => exact fun q h h' => Iff.rfl
    | prf G' => exact fun q h h' => Iff.rfl
    | w D' a' b' E' _ _ => exact fun q h h' => Iff.rfl
    | quot D' a' R' _ => exact fun q h h' => Iff.rfl
    | glue C' ψ ih =>
      exact fun q h h' => ⟨Loc.mono fun s k H m => (ih s _ m s _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m s _ _).2 (H m)⟩
  | pi D a₁ b₁ iha ihb =>
    intro p' L' c
    induction c with
    | base t' => exact fun q h h' => Iff.rfl
    | pi D' a' b' _ _ =>
      exact fun q h h' =>
        ⟨EqBody.symm (h := h) (h' := h') (fun q h h' x x' => rel_symm_iff a₁ a' q h h' x x')
          (fun q h h' => (iha a' q h h').1)
          (fun s hs x d s' hs' x' d' t k k' => (ihb s hs x d (b' s' hs' x' d') t k k').1),
        EqBody.symm (h := h') (h' := h) (fun q h' h x' x => rel_symm_iff a' a₁ q h' h x' x)
          (fun q h' h => (iha a' q h h').2)
          (fun s' hs' x' d' s hs x d t k' k => (ihb s hs x d (b' s' hs' x' d') t k k').2)⟩
    | sigma D' a' b' _ _ => exact fun q h h' => Iff.rfl
    | prf G' => exact fun q h h' => Iff.rfl
    | w D' a' b' E' _ _ => exact fun q h h' => Iff.rfl
    | quot D' a' R' _ => exact fun q h h' => Iff.rfl
    | glue C' ψ ih =>
      exact fun q h h' => ⟨Loc.mono fun s k H m => (ih s _ m s _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m s _ _).2 (H m)⟩
  | sigma D a₁ b₁ iha ihb =>
    intro p' L' c
    induction c with
    | base t' => exact fun q h h' => Iff.rfl
    | pi D' a' b' _ _ => exact fun q h h' => Iff.rfl
    | sigma D' a' b' _ _ =>
      exact fun q h h' =>
        ⟨EqBody.symm (h := h) (h' := h') (fun q h h' x x' => rel_symm_iff a₁ a' q h h' x x')
          (fun q h h' => (iha a' q h h').1)
          (fun s hs x d s' hs' x' d' t k k' => (ihb s hs x d (b' s' hs' x' d') t k k').1),
        EqBody.symm (h := h') (h' := h) (fun q h' h x' x => rel_symm_iff a' a₁ q h' h x' x)
          (fun q h' h => (iha a' q h h').2)
          (fun s' hs' x' d' s hs x d t k' k => (ihb s hs x d (b' s' hs' x' d') t k k').2)⟩
    | prf G' => exact fun q h h' => Iff.rfl
    | w D' a' b' E' _ _ => exact fun q h h' => Iff.rfl
    | quot D' a' R' _ => exact fun q h h' => Iff.rfl
    | glue C' ψ ih =>
      exact fun q h h' => ⟨Loc.mono fun s k H m => (ih s _ m s _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m s _ _).2 (H m)⟩
  | prf G =>
    intro p' L' c
    induction c with
    | base t' => exact fun q h h' => Iff.rfl
    | pi D' a' b' _ _ => exact fun q h h' => Iff.rfl
    | sigma D' a' b' _ _ => exact fun q h h' => Iff.rfl
    | prf G' =>
      exact fun q h h' => ⟨Loc.mono fun s k H => ⟨H.2, H.1⟩, Loc.mono fun s k H => ⟨H.2, H.1⟩⟩
    | w D' a' b' E' _ _ => exact fun q h h' => Iff.rfl
    | quot D' a' R' _ => exact fun q h h' => Iff.rfl
    | glue C' ψ ih =>
      exact fun q h h' => ⟨Loc.mono fun s k H m => (ih s _ m s _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m s _ _).2 (H m)⟩
  | w D a₁ b₁ E iha ihb =>
    intro p' L' c
    induction c with
    | base t' => exact fun q h h' => Iff.rfl
    | pi D' a' b' _ _ => exact fun q h h' => Iff.rfl
    | sigma D' a' b' _ _ => exact fun q h h' => Iff.rfl
    | prf G' => exact fun q h h' => Iff.rfl
    | w D' a' b' E' _ _ =>
      exact fun q h h' =>
        ⟨EqBodyW.symm (h := h) (h' := h') (fun q h h' x x' => rel_symm_iff a₁ a' q h h' x x')
          (fun q h h' => (iha a' q h h').1)
          (fun s hs x d s' hs' x' d' t k k' => (ihb s hs x d (b' s' hs' x' d') t k k').1)
          (fun s hs x d s' hs' x' d' t k k' y y' =>
            (rel_symm_iff (b₁ s hs x d) (b' s' hs' x' d') t k k' y y').1),
        EqBodyW.symm (h := h') (h' := h) (fun q h' h x' x => rel_symm_iff a' a₁ q h' h x' x)
          (fun q h' h => (iha a' q h h').2)
          (fun s' hs' x' d' s hs x d t k' k => (ihb s hs x d (b' s' hs' x' d') t k k').2)
          (fun s' hs' x' d' s hs x d t k' k y' y =>
            (rel_symm_iff (b' s' hs' x' d') (b₁ s hs x d) t k' k y' y).1)⟩
    | quot D' a' R' _ => exact fun q h h' => Iff.rfl
    | glue C' ψ ih =>
      exact fun q h h' => ⟨Loc.mono fun s k H m => (ih s _ m s _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m s _ _).2 (H m)⟩
  | quot D a₁ R iha =>
    intro p' L' c
    induction c with
    | base t' => exact fun q h h' => Iff.rfl
    | pi D' a' b' _ _ => exact fun q h h' => Iff.rfl
    | sigma D' a' b' _ _ => exact fun q h h' => Iff.rfl
    | prf G' => exact fun q h h' => Iff.rfl
    | w D' a' b' E' _ _ => exact fun q h h' => Iff.rfl
    | quot D' a' R' _ =>
      exact fun q h h' =>
        ⟨EqBodyQ.symm (h := h) (h' := h') (fun q h h' x x' => rel_symm_iff a₁ a' q h h' x x')
          (fun q h h' => (iha a' q h h').1),
        EqBodyQ.symm (h := h') (h' := h) (fun q h' h x' x => rel_symm_iff a' a₁ q h' h x' x)
          (fun q h' h => (iha a' q h h').2)⟩
    | glue C' ψ ih =>
      exact fun q h h' => ⟨Loc.mono fun s k H m => (ih s _ m s _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m s _ _).2 (H m)⟩
  | glue C φ ih =>
    intro p' L' c
    cases c with
    | prf G' =>
      exact fun q h h' => ⟨Loc.mono fun s k H m => (ih s _ m _ s _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m _ s _ _).2 (H m)⟩
    | quot D' a' R' =>
      exact fun q h h' => ⟨Loc.mono fun s k H m => (ih s _ m _ s _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m _ s _ _).2 (H m)⟩
    | w D' a' b' E' =>
      exact fun q h h' => ⟨Loc.mono fun s k H m => (ih s _ m _ s _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m _ s _ _).2 (H m)⟩
    | base t' =>
      exact fun q h h' => ⟨Loc.mono fun s k H m => (ih s _ m _ s _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m _ s _ _).2 (H m)⟩
    | pi D' a' b' =>
      exact fun q h h' => ⟨Loc.mono fun s k H m => (ih s _ m _ s _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m _ s _ _).2 (H m)⟩
    | sigma D' a' b' =>
      exact fun q h h' => ⟨Loc.mono fun s k H m => (ih s _ m _ s _ _).1 (H m),
        Loc.mono fun s k H m => (ih s _ m _ s _ _).2 (H m)⟩
    | glue C' ψ =>
      exact fun q h h' =>
        ⟨Loc.mono fun s k H t kt =>
          ⟨fun m m' => (ih _ _ m' _ _ _ _).1 ((H t kt).2 m' m),
            fun m m' => (ih _ _ m' _ _ _ _).1 ((H t kt).1 m' m)⟩,
        Loc.mono fun s k H t kt =>
          ⟨fun m m' => (ih _ _ m _ _ _ _).2 ((H t kt).2 m' m),
            fun m m' => (ih _ _ m _ _ _ _).2 ((H t kt).1 m' m)⟩⟩

/-! ## The laws of a partial equivalence relation

The laws are stated for a triple of codes at three stages, with the code on which the recursion runs first: both
relations are Euclidean and transitive. With the symmetry above these are the laws of a partial equivalence
relation. -/

/-- The laws for a triple of codes, at every stage below the three. -/
structure Law3 {p p' p'' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
    {L'' : ∀ q, K.le q p'' → Type (max v u)} (a : Cd Bs p L) (b : Cd Bs p' L') (c : Cd Bs p'' L'') : Prop where
  eqE : ∀ (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p''),
    eq a b q h h' → eq a c q h h'' → eq b c q h' h''
  eqT : ∀ (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p''),
    eq a b q h h' → eq b c q h' h'' → eq a c q h h''
  relE : ∀ (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p'') x y z,
    eq a b q h h' → eq a c q h h'' → rel a b q h h' x y → rel a c q h h'' x z → rel b c q h' h'' y z
  relT : ∀ (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p'') x y z,
    eq a b q h h' → eq b c q h' h'' → rel a b q h h' x y → rel b c q h' h'' y z → rel a c q h h'' x z

/-- Where the empty sieve covers, all codes are equal. -/
theorem eq_of_bot {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
    (a : Cd Bs p L) (b : Cd Bs p' L') (q : K.P) (h : K.le q p) (h' : K.le q p') (H : Bot q) : eq a b q h h' :=
  eq_loc _ _ _ _ _ (Loc.mono (fun _ _ => False.elim) H)

/-- Where the empty sieve covers, all elements are related. -/
theorem rel_of_bot {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
    (a : Cd Bs p L) (b : Cd Bs p' L') (q : K.P) (h : K.le q p) (h' : K.le q p') x y (H : Bot q) :
    rel a b q h h' x y :=
  rel_loc _ _ _ _ _ _ _ (Loc.mono (fun _ _ => False.elim) H)

/-- The laws for a triple of codes follow from the laws for the triples of their pieces. -/
theorem Law3.of_pieces {p p' p'' : K.P} {L : ∀ q, K.le q p → Type (max v u)}
    {L' : ∀ q, K.le q p' → Type (max v u)} {L'' : ∀ q, K.le q p'' → Type (max v u)} (a : Cd Bs p L)
    (b : Cd Bs p' L') (c : Cd Bs p'' L'')
    (H : ∀ s ks (α : Pc a s ks) s' ks' (β : Pc b s' ks') s'' ks'' (γ : Pc c s'' ks''),
      Law3 (piece a s ks α).cd (piece b s' ks' β).cd (piece c s'' ks'' γ).cd) : Law3 a b c := by
  refine ⟨fun q h h' h'' E1 E2 => ?_, fun q h h' h'' E1 E2 => ?_, fun q h h' h'' x y z E1 E2 R1 R2 => ?_,
    fun q h h' h'' x y z E1 E2 R1 R2 => ?_⟩
  · refine (eq_pieces b c q h' h'').2 (Loc.mono (fun s k ⟨H1, H2⟩ t kt => ⟨fun β γ => ?_, fun β γ => ?_⟩)
      (Loc.and (Loc.her ((eq_pieces a b q h h').1 E1)) (Loc.her ((eq_pieces a c q h h'').1 E2))))
    · exact eq_loc _ _ _ _ _ (Loc.mono (fun u ku ⟨α⟩ =>
        (H _ _ α _ _ β _ _ γ).eqE u _ _ _ ((H1 s (K.refl s) u (K.trans ku kt)).2 α β) ((H2 t kt u ku).2 α γ))
        (pieces_cover a t (K.trans kt (K.trans k h))))
    · exact eq_loc _ _ _ _ _ (Loc.mono (fun u ku ⟨α⟩ =>
        (H _ _ α _ _ β _ _ γ).eqE u _ _ _ ((H1 t kt u ku).2 α β) ((H2 s (K.refl s) u (K.trans ku kt)).2 α γ))
        (pieces_cover a t (K.trans kt (K.trans k h))))
  · refine (eq_pieces a c q h h'').2 (Loc.mono (fun s k ⟨H1, H2⟩ t kt => ⟨fun α γ => ?_, fun α γ => ?_⟩)
      (Loc.and (Loc.her ((eq_pieces a b q h h').1 E1)) (Loc.her ((eq_pieces b c q h' h'').1 E2))))
    · exact eq_loc _ _ _ _ _ (Loc.mono (fun u ku ⟨β⟩ =>
        (H _ _ α _ _ β _ _ γ).eqT u _ _ _ ((H1 s (K.refl s) u (K.trans ku kt)).1 α β) ((H2 t kt u ku).2 β γ))
        (pieces_cover b t (K.trans kt (K.trans k h'))))
    · exact eq_loc _ _ _ _ _ (Loc.mono (fun u ku ⟨β⟩ =>
        (H _ _ α _ _ β _ _ γ).eqT u _ _ _ ((H1 t kt u ku).1 α β) ((H2 s (K.refl s) u (K.trans ku kt)).2 β γ))
        (pieces_cover b t (K.trans kt (K.trans k h'))))
  · refine (rel_pieces b c q h' h'' y z).2 (Loc.mono
      (fun s k ⟨⟨H1, H2⟩, G1, G2⟩ t kt => ⟨fun β γ => ?_, fun β γ => ?_⟩)
      (Loc.and (Loc.and (Loc.her ((eq_pieces a b q h h').1 E1)) (Loc.her ((eq_pieces a c q h h'').1 E2)))
        (Loc.and (Loc.her ((rel_pieces a b q h h' x y).1 R1)) (Loc.her ((rel_pieces a c q h h'' x z).1 R2)))))
    · exact rel_loc _ _ _ _ _ _ _ (Loc.mono (fun u ku ⟨α⟩ =>
        (H _ _ α _ _ β _ _ γ).relE u _ _ _ _ _ _ ((H1 s (K.refl s) u (K.trans ku kt)).2 α β)
          ((H2 t kt u ku).2 α γ) ((G1 s (K.refl s) u (K.trans ku kt)).2 α β) ((G2 t kt u ku).2 α γ))
        (pieces_cover a t (K.trans kt (K.trans k h))))
    · exact rel_loc _ _ _ _ _ _ _ (Loc.mono (fun u ku ⟨α⟩ =>
        (H _ _ α _ _ β _ _ γ).relE u _ _ _ _ _ _ ((H1 t kt u ku).2 α β)
          ((H2 s (K.refl s) u (K.trans ku kt)).2 α γ) ((G1 t kt u ku).2 α β)
          ((G2 s (K.refl s) u (K.trans ku kt)).2 α γ))
        (pieces_cover a t (K.trans kt (K.trans k h))))
  · refine (rel_pieces a c q h h'' x z).2 (Loc.mono
      (fun s k ⟨⟨H1, H2⟩, G1, G2⟩ t kt => ⟨fun α γ => ?_, fun α γ => ?_⟩)
      (Loc.and (Loc.and (Loc.her ((eq_pieces a b q h h').1 E1)) (Loc.her ((eq_pieces b c q h' h'').1 E2)))
        (Loc.and (Loc.her ((rel_pieces a b q h h' x y).1 R1)) (Loc.her ((rel_pieces b c q h' h'' y z).1 R2)))))
    · exact rel_loc _ _ _ _ _ _ _ (Loc.mono (fun u ku ⟨β⟩ =>
        (H _ _ α _ _ β _ _ γ).relT u _ _ _ _ _ _ ((H1 s (K.refl s) u (K.trans ku kt)).1 α β)
          ((H2 t kt u ku).2 β γ) ((G1 s (K.refl s) u (K.trans ku kt)).1 α β) ((G2 t kt u ku).2 β γ))
        (pieces_cover b t (K.trans kt (K.trans k h'))))
    · exact rel_loc _ _ _ _ _ _ _ (Loc.mono (fun u ku ⟨β⟩ =>
        (H _ _ α _ _ β _ _ γ).relT u _ _ _ _ _ _ ((H1 t kt u ku).1 α β)
          ((H2 s (K.refl s) u (K.trans ku kt)).2 β γ) ((G1 t kt u ku).1 α β)
          ((G2 s (K.refl s) u (K.trans ku kt)).2 β γ))
        (pieces_cover b t (K.trans kt (K.trans k h'))))

/-! ### Products and sums -/

section Core

variable {p p' p'' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {L'' : ∀ q, K.le q p'' → Type (max v u)}
  {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
  {M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)}
  {D'' : ∀ q (h : K.le q p''), Sec.{v, u} L'' q h → Prop}
  {M'' : ∀ q (h : K.le q p'') (x : Sec.{v, u} L'' q h), D'' q h x → ∀ s, K.le s q → Type (max v u)}

/-- The equality of two products, or of two sums, with the given components. -/
abbrev EqB (a : Cd Bs p L)
    (b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d))
    (a' : Cd Bs p' L')
    (b' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x), Cd Bs q (M' q h x d))
    (q : K.P) (h : K.le q p) (h' : K.le q p') : Prop :=
  EqBody D D' (fun q h h' => rel a a' q h h') (fun q h h' => eq a a' q h h')
    (fun s hs x d s' hs' x' d' t k k' => eq (b s hs x d) (b' s' hs' x' d') t k k') q h h'

variable (a : Cd Bs p L) (b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d))
  (a' : Cd Bs p' L') (b' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x), Cd Bs q (M' q h x d))
  (a'' : Cd Bs p'' L'')
  (b'' : ∀ q (h : K.le q p'') (x : Sec.{v, u} L'' q h) (d : D'' q h x), Cd Bs q (M'' q h x d))

theorem eqB_trans
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a b' c')
    (ihb : ∀ q h x d {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 (b q h x d) b' c')
    (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p'') (E1 : EqB a b a' b' q h h')
    (E2 : EqB a' b' a'' b'' q h' h'') : EqB a b a'' b'' q h h'' := by
  refine Loc.mono (fun s k ⟨H1, H2⟩ => ?_) (Loc.and (Loc.her E1) (Loc.her E2))
  have A1 := H1 s (K.refl s)
  have A2 := H2 s (K.refl s)
  refine ⟨(iha a' a'').eqT s _ _ _ A1.1 A2.1, fun t kt => ⟨fun x x'' d d'' r => ?_, fun x x'' d d'' r => ?_⟩,
    fun x d => ?_, fun x'' d'' => ?_⟩
  · refine eq_loc _ _ _ _ _ (Loc.mono (fun u ku ⟨x', d', r'⟩ => ?_) (Loc.res (A1.2.2.1 x d) t kt))
    have B1 := H1 u (K.trans ku kt)
    have B2 := H2 u (K.trans ku kt)
    have e1 := (A1.2.1 u (K.trans ku kt)).1 x x' d d' r'
    have r2 := (iha a' a'').relE u _ _ _ _ _ _ B1.1 ((iha a' a'').eqT u _ _ _ B1.1 B2.1) r'
      (rel_mono _ _ _ _ _ _ _ r u ku)
    have e2 := ((H2 t kt).2.1 u ku).2 x' x'' d' d'' r2
    exact (ihb _ _ x d _ _).eqT u _ _ _ e1 e2
  · have T1 := H1 t kt
    refine eq_loc _ _ _ _ _ (Loc.mono (fun u ku ⟨x', d', r'⟩ => ?_) (T1.2.2.1 x d))
    have B1 := H1 u (K.trans ku kt)
    have B2 := H2 u (K.trans ku kt)
    have e1 := (T1.2.1 u ku).1 x x' d d' r'
    have r2 := (iha a' a'').relE u _ _ _ _ _ _ B1.1 ((iha a' a'').eqT u _ _ _ B1.1 B2.1) r'
      (rel_mono _ _ _ _ _ _ _ r u ku)
    have e2 := (A2.2.1 u (K.trans ku kt)).2 x' x'' d' d'' r2
    exact (ihb _ _ x d _ _).eqT u _ _ _ e1 e2
  · refine Loc.bind (A1.2.2.1 x d) (fun t kt G => ?_)
    obtain ⟨x', d', r'⟩ := G t (K.refl t)
    refine Loc.mono (fun u ku ⟨x'', d'', r''⟩ => ⟨x'', d'', ?_⟩) ((H2 t kt).2.2.1 x' d')
    exact (iha a' a'').relT u _ _ _ _ _ _ (H1 u (K.trans ku kt)).1 (H2 u (K.trans ku kt)).1
      (rel_mono _ _ _ _ _ _ _ r' u ku) r''
  · refine Loc.bind (A2.2.2.2 x'' d'') (fun t kt G => ?_)
    obtain ⟨x', d', r'⟩ := G t (K.refl t)
    refine Loc.mono (fun u ku ⟨x, d, r''⟩ => ⟨x, d, ?_⟩) ((H1 t kt).2.2.2 x' d')
    exact (iha a' a'').relT u _ _ _ _ _ _ (H1 u (K.trans ku kt)).1 (H2 u (K.trans ku kt)).1 r''
      (rel_mono _ _ _ _ _ _ _ r' u ku)

theorem eqB_euclid
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a b' c')
    (ihb : ∀ q h x d {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 (b q h x d) b' c')
    (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p'') (E1 : EqB a b a' b' q h h')
    (E2 : EqB a b a'' b'' q h h'') : EqB a' b' a'' b'' q h' h'' := by
  refine Loc.mono (fun s k ⟨H1, H2⟩ => ?_) (Loc.and (Loc.her E1) (Loc.her E2))
  have A1 := H1 s (K.refl s)
  have A2 := H2 s (K.refl s)
  refine ⟨(iha a' a'').eqE s _ _ _ A1.1 A2.1, fun t kt => ⟨fun x' x'' d' d'' r => ?_, fun x' x'' d' d'' r => ?_⟩,
    fun x' d' => ?_, fun x'' d'' => ?_⟩
  · refine eq_loc _ _ _ _ _ (Loc.mono (fun u ku ⟨x, d, r'⟩ => ?_) (Loc.res (A1.2.2.2 x' d') t kt))
    have B1 := H1 u (K.trans ku kt)
    have B2 := H2 u (K.trans ku kt)
    have e1 := (A1.2.1 u (K.trans ku kt)).2 x x' d d' r'
    have r2 := (iha a' a'').relT u _ _ _ _ _ _ B1.1 ((iha a' a'').eqE u _ _ _ B1.1 B2.1) r'
      (rel_mono _ _ _ _ _ _ _ r u ku)
    have e2 := ((H2 t kt).2.1 u ku).2 x x'' d d'' r2
    exact (ihb _ _ x d _ _).eqE u _ _ _ e1 e2
  · have T1 := H1 t kt
    refine eq_loc _ _ _ _ _ (Loc.mono (fun u ku ⟨x, d, r'⟩ => ?_) (T1.2.2.2 x' d'))
    have B1 := H1 u (K.trans ku kt)
    have B2 := H2 u (K.trans ku kt)
    have e1 := (T1.2.1 u ku).2 x x' d d' r'
    have r2 := (iha a' a'').relT u _ _ _ _ _ _ B1.1 ((iha a' a'').eqE u _ _ _ B1.1 B2.1) r'
      (rel_mono _ _ _ _ _ _ _ r u ku)
    have e2 := (A2.2.1 u (K.trans ku kt)).2 x x'' d d'' r2
    exact (ihb _ _ x d _ _).eqE u _ _ _ e1 e2
  · refine Loc.bind (A1.2.2.2 x' d') (fun t kt G => ?_)
    obtain ⟨x, d, r'⟩ := G t (K.refl t)
    refine Loc.mono (fun u ku ⟨x'', d'', r''⟩ => ⟨x'', d'', ?_⟩) ((H2 t kt).2.2.1 x d)
    exact (iha a' a'').relE u _ _ _ _ _ _ (H1 u (K.trans ku kt)).1 (H2 u (K.trans ku kt)).1
      (rel_mono _ _ _ _ _ _ _ r' u ku) r''
  · refine Loc.bind (A2.2.2.2 x'' d'') (fun t kt G => ?_)
    obtain ⟨x, d, r'⟩ := G t (K.refl t)
    refine Loc.mono (fun u ku ⟨x', d', r''⟩ => ⟨x', d', ?_⟩) ((H1 t kt).2.2.1 x d)
    exact (iha a' a'').relE u _ _ _ _ _ _ (H1 u (K.trans ku kt)).1 (H2 u (K.trans ku kt)).1 r''
      (rel_mono _ _ _ _ _ _ _ r' u ku)

theorem pi_relE
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a b' c')
    (ihb : ∀ q h x d {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 (b q h x d) b' c')
    (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p'') f g g' (E1 : EqB a b a' b' q h h')
    (E2 : EqB a b a'' b'' q h h'') (R1 : rel (.pi D a b) (.pi D' a' b') q h h' f g)
    (R2 : rel (.pi D a b) (.pi D'' a'' b'') q h h'' f g') :
    rel (.pi D' a' b') (.pi D'' a'' b'') q h' h'' g g' := by
  refine Loc.mono (fun s k ⟨⟨H1, H2⟩, G1, G2⟩ t kt => ⟨fun x' x'' d' d'' r => ?_, fun x' x'' d' d'' r => ?_⟩)
    (Loc.and (Loc.and (Loc.her E1) (Loc.her E2)) (Loc.and (Loc.her R1) (Loc.her R2)))
  · have A1 := H1 s (K.refl s)
    refine rel_loc _ _ _ _ _ _ _ (Loc.mono (fun u ku ⟨x, d, r'⟩ => ?_) (Loc.res (A1.2.2.2 x' d') t kt))
    have B1 := H1 u (K.trans ku kt)
    have B2 := H2 u (K.trans ku kt)
    have e1 := (A1.2.1 u (K.trans ku kt)).2 x x' d d' r'
    have r2 := (iha a' a'').relT u _ _ _ _ _ _ B1.1 ((iha a' a'').eqE u _ _ _ B1.1 B2.1) r'
      (rel_mono _ _ _ _ _ _ _ r u ku)
    have e2 := ((H2 t kt).2.1 u ku).2 x x'' d d'' r2
    have s1 := (G1 s (K.refl s) u (K.trans ku kt)).2 x x' d d' r'
    have s2 := (G2 t kt u ku).2 x x'' d d'' r2
    exact (ihb _ _ x d _ _).relE u _ _ _ _ _ _ e1 e2 s1 s2
  · have T1 := H1 t kt
    refine rel_loc _ _ _ _ _ _ _ (Loc.mono (fun u ku ⟨x, d, r'⟩ => ?_) (T1.2.2.2 x' d'))
    have B1 := H1 u (K.trans ku kt)
    have B2 := H2 u (K.trans ku kt)
    have e1 := (T1.2.1 u ku).2 x x' d d' r'
    have r2 := (iha a' a'').relT u _ _ _ _ _ _ B1.1 ((iha a' a'').eqE u _ _ _ B1.1 B2.1) r'
      (rel_mono _ _ _ _ _ _ _ r u ku)
    have e2 := ((H2 s (K.refl s)).2.1 u (K.trans ku kt)).2 x x'' d d'' r2
    have s1 := (G1 t kt u ku).2 x x' d d' r'
    have s2 := (G2 s (K.refl s) u (K.trans ku kt)).2 x x'' d d'' r2
    exact (ihb _ _ x d _ _).relE u _ _ _ _ _ _ e1 e2 s1 s2

theorem pi_relT
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a b' c')
    (ihb : ∀ q h x d {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 (b q h x d) b' c')
    (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p'') f g g' (E1 : EqB a b a' b' q h h')
    (E2 : EqB a' b' a'' b'' q h' h'') (R1 : rel (.pi D a b) (.pi D' a' b') q h h' f g)
    (R2 : rel (.pi D' a' b') (.pi D'' a'' b'') q h' h'' g g') :
    rel (.pi D a b) (.pi D'' a'' b'') q h h'' f g' := by
  refine Loc.mono (fun s k ⟨⟨H1, H2⟩, G1, G2⟩ t kt => ⟨fun x x'' d d'' r => ?_, fun x x'' d d'' r => ?_⟩)
    (Loc.and (Loc.and (Loc.her E1) (Loc.her E2)) (Loc.and (Loc.her R1) (Loc.her R2)))
  · have A1 := H1 s (K.refl s)
    refine rel_loc _ _ _ _ _ _ _ (Loc.mono (fun u ku ⟨x', d', r'⟩ => ?_) (Loc.res (A1.2.2.1 x d) t kt))
    have B1 := H1 u (K.trans ku kt)
    have B2 := H2 u (K.trans ku kt)
    have e1 := (A1.2.1 u (K.trans ku kt)).1 x x' d d' r'
    have r2 := (iha a' a'').relE u _ _ _ _ _ _ B1.1 ((iha a' a'').eqT u _ _ _ B1.1 B2.1) r'
      (rel_mono _ _ _ _ _ _ _ r u ku)
    have e2 := ((H2 t kt).2.1 u ku).2 x' x'' d' d'' r2
    have s1 := (G1 s (K.refl s) u (K.trans ku kt)).1 x x' d d' r'
    have s2 := (G2 t kt u ku).2 x' x'' d' d'' r2
    exact (ihb _ _ x d _ _).relT u _ _ _ _ _ _ e1 e2 s1 s2
  · have T1 := H1 t kt
    refine rel_loc _ _ _ _ _ _ _ (Loc.mono (fun u ku ⟨x', d', r'⟩ => ?_) (T1.2.2.1 x d))
    have B1 := H1 u (K.trans ku kt)
    have B2 := H2 u (K.trans ku kt)
    have e1 := (T1.2.1 u ku).1 x x' d d' r'
    have r2 := (iha a' a'').relE u _ _ _ _ _ _ B1.1 ((iha a' a'').eqT u _ _ _ B1.1 B2.1) r'
      (rel_mono _ _ _ _ _ _ _ r u ku)
    have e2 := ((H2 s (K.refl s)).2.1 u (K.trans ku kt)).2 x' x'' d' d'' r2
    have s1 := (G1 t kt u ku).1 x x' d d' r'
    have s2 := (G2 s (K.refl s) u (K.trans ku kt)).2 x' x'' d' d'' r2
    exact (ihb _ _ x d _ _).relT u _ _ _ _ _ _ e1 e2 s1 s2

theorem sigma_relE
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a b' c')
    (ihb : ∀ q h x d {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 (b q h x d) b' c')
    (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p'') z z' z'' (E1 : EqB a b a' b' q h h')
    (E2 : EqB a b a'' b'' q h h'') (R1 : rel (.sigma D a b) (.sigma D' a' b') q h h' z z')
    (R2 : rel (.sigma D a b) (.sigma D'' a'' b'') q h h'' z z'') :
    rel (.sigma D' a' b') (.sigma D'' a'' b'') q h' h'' z' z'' := by
  refine Loc.mono (fun s k ⟨⟨H1, H2⟩, G1, G2⟩ t kt => ?_)
    (Loc.and (Loc.and (Loc.her E1) (Loc.her E2)) (Loc.and (Loc.her R1) (Loc.her R2)))
  have B1 := H1 t kt
  have B2 := H2 t kt
  have p1 := (G1 s (K.refl s) t kt).2
  have p2 := (G2 t kt t (K.refl t)).1
  have q1 := (G1 t kt t (K.refl t)).1
  have q2 := (G2 s (K.refl s) t kt).2
  exact ⟨⟨(iha a' a'').relE t _ _ _ _ _ _ B1.1 B2.1 p1.1 p2.1,
      (ihb _ _ _ _ _ _).relE t _ _ _ _ _ _ (((H1 s (K.refl s)).2.1 t kt).2 _ _ _ _ p1.1)
        ((B2.2.1 t (K.refl t)).1 _ _ _ _ p2.1) p1.2 p2.2⟩,
    ⟨(iha a' a'').relE t _ _ _ _ _ _ B1.1 B2.1 q1.1 q2.1,
      (ihb _ _ _ _ _ _).relE t _ _ _ _ _ _ ((B1.2.1 t (K.refl t)).1 _ _ _ _ q1.1)
        (((H2 s (K.refl s)).2.1 t kt).2 _ _ _ _ q2.1) q1.2 q2.2⟩⟩

theorem sigma_relT
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a b' c')
    (ihb : ∀ q h x d {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 (b q h x d) b' c')
    (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p'') z z' z'' (E1 : EqB a b a' b' q h h')
    (E2 : EqB a' b' a'' b'' q h' h'') (R1 : rel (.sigma D a b) (.sigma D' a' b') q h h' z z')
    (R2 : rel (.sigma D' a' b') (.sigma D'' a'' b'') q h' h'' z' z'') :
    rel (.sigma D a b) (.sigma D'' a'' b'') q h h'' z z'' := by
  refine Loc.mono (fun s k ⟨⟨H1, H2⟩, G1, G2⟩ t kt => ?_)
    (Loc.and (Loc.and (Loc.her E1) (Loc.her E2)) (Loc.and (Loc.her R1) (Loc.her R2)))
  have B1 := H1 t kt
  have B2 := H2 t kt
  have p1 := (G1 s (K.refl s) t kt).1
  have p2 := (G2 t kt t (K.refl t)).1
  have q1 := (G1 t kt t (K.refl t)).1
  have q2 := (G2 s (K.refl s) t kt).2
  exact ⟨⟨(iha a' a'').relT t _ _ _ _ _ _ B1.1 B2.1 p1.1 p2.1,
      (ihb _ _ _ _ _ _).relT t _ _ _ _ _ _ (((H1 s (K.refl s)).2.1 t kt).1 _ _ _ _ p1.1)
        ((B2.2.1 t (K.refl t)).1 _ _ _ _ p2.1) p1.2 p2.2⟩,
    ⟨(iha a' a'').relT t _ _ _ _ _ _ B1.1 B2.1 q1.1 q2.1,
      (ihb _ _ _ _ _ _).relT t _ _ _ _ _ _ ((B1.2.1 t (K.refl t)).1 _ _ _ _ q1.1)
        (((H2 s (K.refl s)).2.1 t kt).2 _ _ _ _ q2.1) q1.2 q2.2⟩⟩

/-- The laws for three products. -/
theorem law_pi
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a b' c')
    (ihb : ∀ q h x d {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 (b q h x d) b' c') :
    Law3 (.pi D a b) (.pi D' a' b') (.pi D'' a'' b'') :=
  ⟨fun q h h' h'' E1 E2 => eqB_euclid a b a' b' a'' b'' iha ihb q h h' h'' E1 E2,
    fun q h h' h'' E1 E2 => eqB_trans a b a' b' a'' b'' iha ihb q h h' h'' E1 E2,
    fun q h h' h'' f g g' E1 E2 R1 R2 => pi_relE a b a' b' a'' b'' iha ihb q h h' h'' f g g' E1 E2 R1 R2,
    fun q h h' h'' f g g' E1 E2 R1 R2 => pi_relT a b a' b' a'' b'' iha ihb q h h' h'' f g g' E1 E2 R1 R2⟩

/-- The laws for three sums. -/
theorem law_sigma
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a b' c')
    (ihb : ∀ q h x d {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 (b q h x d) b' c') :
    Law3 (.sigma D a b) (.sigma D' a' b') (.sigma D'' a'' b'') :=
  ⟨fun q h h' h'' E1 E2 => eqB_euclid a b a' b' a'' b'' iha ihb q h h' h'' E1 E2,
    fun q h h' h'' E1 E2 => eqB_trans a b a' b' a'' b'' iha ihb q h h' h'' E1 E2,
    fun q h h' h'' z z' z'' E1 E2 R1 R2 =>
      sigma_relE a b a' b' a'' b'' iha ihb q h h' h'' z z' z'' E1 E2 R1 R2,
    fun q h h' h'' z z' z'' E1 E2 R1 R2 =>
      sigma_relT a b a' b' a'' b'' iha ihb q h h' h'' z z' z'' E1 E2 R1 R2⟩

end Core

/-! ### W-types -/

section CoreW

variable {p p' p'' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {L'' : ∀ q, K.le q p'' → Type (max v u)}
  {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u} (M q h x d) s k → Prop}
  {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
  {M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)}
  {E' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x) s (k : K.le s q),
    Sec.{v, u} (M' q h x d) s k → Prop}
  {D'' : ∀ q (h : K.le q p''), Sec.{v, u} L'' q h → Prop}
  {M'' : ∀ q (h : K.le q p'') (x : Sec.{v, u} L'' q h), D'' q h x → ∀ s, K.le s q → Type (max v u)}
  {E'' : ∀ q (h : K.le q p'') (x : Sec.{v, u} L'' q h) (d : D'' q h x) s (k : K.le s q),
    Sec.{v, u} (M'' q h x d) s k → Prop}

/-- The equality of two W-types with the given components. -/
abbrev EqWB (a : Cd Bs p L)
    (b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d))
    (E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
      Sec.{v, u} (M q h x d) s k → Prop)
    (a' : Cd Bs p' L')
    (b' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x), Cd Bs q (M' q h x d))
    (E' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x) s (k : K.le s q),
      Sec.{v, u} (M' q h x d) s k → Prop)
    (q : K.P) (h : K.le q p) (h' : K.le q p') : Prop :=
  EqBodyW D D' E E' (fun q h h' => rel a a' q h h') (fun q h h' => eq a a' q h h')
    (fun s hs x d s' hs' x' d' t k k' => eq (b s hs x d) (b' s' hs' x' d') t k k')
    (fun s hs x d s' hs' x' d' t k k' => rel (b s hs x d) (b' s' hs' x' d') t k k') q h h'

/-- The relation of the sections of trees of two W-types with the given components. -/
abbrev RelWB (a : Cd Bs p L)
    (b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d))
    (E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
      Sec.{v, u} (M q h x d) s k → Prop)
    (a' : Cd Bs p' L')
    (b' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x), Cd Bs q (M' q h x d))
    (E' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x) s (k : K.le s q),
      Sec.{v, u} (M' q h x d) s k → Prop)
    (q : K.P) (h : K.le q p) (h' : K.le q p') (z : Sec.{v, u} (Tr L D M E) q h)
    (z' : Sec.{v, u} (Tr L' D' M' E') q h') : Prop :=
  SR (E := E) (E' := E') (fun t k k' => rel a a' t k k')
    (fun s hs x d s' hs' x' d' t k k' => rel (b s hs x d) (b' s' hs' x' d') t k k') q h h' z z'

variable (a : Cd Bs p L) (b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d))
  (a' : Cd Bs p' L') (b' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x), Cd Bs q (M' q h x d))
  (a'' : Cd Bs p'' L'')
  (b'' : ∀ q (h : K.le q p'') (x : Sec.{v, u} L'' q h) (d : D'' q h x), Cd Bs q (M'' q h x d))

theorem eqWB_trans
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a b' c')
    (ihb : ∀ q h x d {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 (b q h x d) b' c')
    (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p'') (E1 : EqWB a b E a' b' E' q h h')
    (E2 : EqWB a' b' E' a'' b'' E'' q h' h'') : EqWB a b E a'' b'' E'' q h h'' := by
  refine EqBodyW.loc (Loc.mono (fun q₀ k₀ ⟨G1, G2⟩ => ?_) (Loc.and (Loc.her E1) (Loc.her E2)))
  have e1 : ∀ t, K.le t q₀ → ∀ k k', eq a a' t k k' := fun t kt _ _ => (G1 t kt).1
  have e2 : ∀ t, K.le t q₀ → ∀ k k', eq a' a'' t k k' := fun t kt _ _ => (G2 t kt).1
  refine EqBodyW.trans ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (EqBodyW.mono E1 q₀ k₀) (EqBodyW.mono E2 q₀ k₀)
  · exact fun t k₁ k₂ k₃ _ E12 E23 => (iha a' a'').eqT t _ _ _ E12 E23
  · exact fun t k₁ k₂ k₃ x y z kt R12 R23 =>
      (iha a' a'').relT t _ _ _ _ _ _ (e1 t kt _ _) (e2 t kt _ _) R12 R23
  · exact fun t k₁ k₂ k₃ x y z kt R12 R13 => (iha a' a'').relE t _ _ _ _ _ _ (e1 t kt _ _)
      ((iha a' a'').eqT t _ _ _ (e1 t kt k₁ k₂) (e2 t kt k₂ k₃)) R12 R13
  · exact fun t k₁ k₂ x y R w kw => rel_mono _ _ _ _ _ _ _ R w kw
  · exact fun t k₁ k₂ x y R w kw => rel_mono _ _ _ _ _ _ _ R w kw
  · exact fun t k₁ k₂ x y R w kw => rel_mono _ _ _ _ _ _ _ R w kw
  · exact fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₁ k₂ k₃ _ B12 B23 =>
      (ihb s₁ hs₁ x₁ d₁ _ _).eqT t _ _ _ B12 B23
  · exact fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ B w kw => eq_mono _ _ _ _ _ B w kw
  · exact fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ B w kw => eq_mono _ _ _ _ _ B w kw
  · exact fun s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ t k₁ k₃ H => eq_loc _ _ _ _ _ H
  · exact fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₁ k₂ k₃ y₁ y₂ y₃ _ B12 B23 R12 R23 =>
      (ihb s₁ hs₁ x₁ d₁ _ _).relT t _ _ _ _ _ _ B12 B23 R12 R23
  · exact fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ y₁ y₂ R w kw => rel_mono _ _ _ _ _ _ _ R w kw
  · exact fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ y₁ y₂ R w kw => rel_mono _ _ _ _ _ _ _ R w kw

theorem eqWB_euclid
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a b' c')
    (ihb : ∀ q h x d {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 (b q h x d) b' c')
    (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p'') (E1 : EqWB a b E a' b' E' q h h')
    (E2 : EqWB a b E a'' b'' E'' q h h'') : EqWB a' b' E' a'' b'' E'' q h' h'' := by
  refine EqBodyW.loc (Loc.mono (fun q₀ k₀ ⟨G1, G2⟩ => ?_) (Loc.and (Loc.her E1) (Loc.her E2)))
  have e1 : ∀ t, K.le t q₀ → ∀ k k', eq a a' t k k' := fun t kt _ _ => (G1 t kt).1
  have e2 : ∀ t, K.le t q₀ → ∀ k k', eq a a'' t k k' := fun t kt _ _ => (G2 t kt).1
  have E1' : EqWB a' b' E' a b E q₀ (K.trans k₀ h') (K.trans k₀ h) :=
    EqBodyW.symm (fun q h h' x x' => rel_symm_iff a a' q h h' x x') (fun q h h' => (eq_symm_iff a a' q h h').1)
      (fun s hs x d s' hs' x' d' t k k' => (eq_symm_iff (b s hs x d) (b' s' hs' x' d') t k k').1)
      (fun s hs x d s' hs' x' d' t k k' y y' => (rel_symm_iff (b s hs x d) (b' s' hs' x' d') t k k' y y').1)
      (EqBodyW.mono E1 q₀ k₀)
  refine EqBodyW.trans ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ E1' (EqBodyW.mono E2 q₀ k₀)
  · exact fun t k₁ k₂ k₃ _ E12 E23 => (iha a' a'').eqE t _ _ _ ((eq_symm_iff a' a t _ _).1 E12) E23
  · exact fun t k₁ k₂ k₃ x y z kt R12 R23 =>
      (iha a' a'').relE t _ _ _ _ _ _ (e1 t kt _ _) (e2 t kt _ _) ((rel_symm_iff a' a t _ _ _ _).1 R12) R23
  · exact fun t k₁ k₂ k₃ x y z kt R12 R13 => (iha a' a'').relT t _ _ _ _ _ _ (e1 t kt _ _)
      ((iha a' a'').eqE t _ _ _ (e1 t kt k₂ k₁) (e2 t kt k₂ k₃)) ((rel_symm_iff a' a t _ _ _ _).1 R12) R13
  · exact fun t k₁ k₂ x y R w kw => rel_mono _ _ _ _ _ _ _ R w kw
  · exact fun t k₁ k₂ x y R w kw => rel_mono _ _ _ _ _ _ _ R w kw
  · exact fun t k₁ k₂ x y R w kw => rel_mono _ _ _ _ _ _ _ R w kw
  · exact fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₁ k₂ k₃ _ B12 B23 =>
      (ihb s₂ hs₂ x₂ d₂ _ _).eqE t _ _ _ ((eq_symm_iff (b' s₁ hs₁ x₁ d₁) (b s₂ hs₂ x₂ d₂) t _ _).1 B12) B23
  · exact fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ B w kw => eq_mono _ _ _ _ _ B w kw
  · exact fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ B w kw => eq_mono _ _ _ _ _ B w kw
  · exact fun s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ t k₁ k₃ H => eq_loc _ _ _ _ _ H
  · exact fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₁ k₂ k₃ y₁ y₂ y₃ _ B12 B23 R12 R23 =>
      (ihb s₂ hs₂ x₂ d₂ _ _).relE t _ _ _ _ _ _
        ((eq_symm_iff (b' s₁ hs₁ x₁ d₁) (b s₂ hs₂ x₂ d₂) t _ _).1 B12) B23
        ((rel_symm_iff (b' s₁ hs₁ x₁ d₁) (b s₂ hs₂ x₂ d₂) t _ _ _ _).1 R12) R23
  · exact fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ y₁ y₂ R w kw => rel_mono _ _ _ _ _ _ _ R w kw
  · exact fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ y₁ y₂ R w kw => rel_mono _ _ _ _ _ _ _ R w kw

theorem w_relE
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a b' c')
    (ihb : ∀ q h x d {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 (b q h x d) b' c')
    (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p'') z z' z'' (E1 : EqWB a b E a' b' E' q h h')
    (E2 : EqWB a b E a'' b'' E'' q h h'') (R1 : RelWB a b E a' b' E' q h h' z z')
    (R2 : RelWB a b E a'' b'' E'' q h h'' z z'') : RelWB a' b' E' a'' b'' E'' q h' h'' z' z'' := by
  refine SR_loc _ _ (Loc.mono (fun q₀ k₀ ⟨G1, G2⟩ => ?_) (Loc.and (Loc.her E1) (Loc.her E2)))
  refine SR_euclid q₀ ?_ ?_ ?_ ?_ (K.refl q₀) (SR_mono _ _ R1 q₀ k₀) (SR_mono _ _ R2 q₀ k₀)
  · exact fun t k₁ k₂ k₃ x y z kt R12 R13 => (iha a' a'').relE t _ _ _ _ _ _ (G1 t kt).1 (G2 t kt).1 R12 R13
  · exact fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₁ k₂ k₃ y₁ y₂ y₃ kt A12 A13 _ B12 B23 =>
      have b12 := ((G1 t kt).2.1 s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ k₁ k₂ A12).1
      have b13 := ((G2 t kt).2.1 s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ k₁ k₃ A13).1
      (ihb s₁ hs₁ x₁ d₁ _ _).relT t _ _ _ _ _ _ b12 ((ihb s₁ hs₁ x₁ d₁ _ _).eqE t _ _ _ b12 b13) B12 B23
  · exact fun s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₂ k₃ y₂ y₃ _ R w kw => rel_mono _ _ _ _ _ _ _ R w kw
  · exact fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ kt A12 y₂ e₂ =>
      ((G1 t kt).2.1 s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ k₁ k₂ A12).2.2 t k₂ (K.refl t) y₂ e₂

theorem w_relT
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a b' c')
    (ihb : ∀ q h x d {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 (b q h x d) b' c')
    (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p'') z z' z'' (E1 : EqWB a b E a' b' E' q h h')
    (E2 : EqWB a' b' E' a'' b'' E'' q h' h'') (R1 : RelWB a b E a' b' E' q h h' z z')
    (R2 : RelWB a' b' E' a'' b'' E'' q h' h'' z' z'') : RelWB a b E a'' b'' E'' q h h'' z z'' := by
  refine SR_loc _ _ (Loc.mono (fun q₀ k₀ ⟨G1, G2⟩ => ?_) (Loc.and (Loc.her E1) (Loc.her E2)))
  refine SR_trans q₀ ?_ ?_ ?_ ?_ (K.refl q₀) (SR_mono _ _ R1 q₀ k₀) (SR_mono _ _ R2 q₀ k₀)
  · exact fun t k₁ k₂ k₃ x y z kt R12 R23 => (iha a' a'').relT t _ _ _ _ _ _ (G1 t kt).1 (G2 t kt).1 R12 R23
  · exact fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₁ k₂ k₃ y₁ y₂ y₃ kt A12 A23 _ B12 B13 =>
      have b12 := ((G1 t kt).2.1 s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ k₁ k₂ A12).1
      have b23 := ((G2 t kt).2.1 s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ k₂ k₃ A23).1
      (ihb s₁ hs₁ x₁ d₁ _ _).relE t _ _ _ _ _ _ b12 ((ihb s₁ hs₁ x₁ d₁ _ _).eqT t _ _ _ b12 b23) B12 B13
  · exact fun s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ t k₁ k₃ y₁ y₃ _ R w kw => rel_mono _ _ _ _ _ _ _ R w kw
  · exact fun s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ kt A12 y₁ e₁ =>
      ((G1 t kt).2.1 s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ k₁ k₂ A12).2.1 t k₁ (K.refl t) y₁ e₁

/-- The laws for three W-types. -/
theorem law_w
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a b' c')
    (ihb : ∀ q h x d {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 (b q h x d) b' c') :
    Law3 (.w D a b E) (.w D' a' b' E') (.w D'' a'' b'' E'') :=
  ⟨fun q h h' h'' E1 E2 => eqWB_euclid a b a' b' a'' b'' iha ihb q h h' h'' E1 E2,
    fun q h h' h'' E1 E2 => eqWB_trans a b a' b' a'' b'' iha ihb q h h' h'' E1 E2,
    fun q h h' h'' z z' z'' E1 E2 R1 R2 => w_relE a b a' b' a'' b'' iha ihb q h h' h'' z z' z'' E1 E2 R1 R2,
    fun q h h' h'' z z' z'' E1 E2 R1 R2 => w_relT a b a' b' a'' b'' iha ihb q h h' h'' z z' z'' E1 E2 R1 R2⟩

end CoreW

/-! ### Quotients -/

section CoreQ

variable {p p' p'' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {L'' : ∀ q, K.le q p'' → Type (max v u)}
  {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {R : ∀ q (h : K.le q p), Sec.{v, u} L q h → Sec.{v, u} L q h → Prop}
  {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
  {R' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Sec.{v, u} L' q h → Prop}
  {D'' : ∀ q (h : K.le q p''), Sec.{v, u} L'' q h → Prop}
  {R'' : ∀ q (h : K.le q p''), Sec.{v, u} L'' q h → Sec.{v, u} L'' q h → Prop}

/-- The equality of two quotients with the given components. -/
abbrev EqQB (D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop) (a : Cd Bs p L)
    (R : ∀ q (h : K.le q p), Sec.{v, u} L q h → Sec.{v, u} L q h → Prop)
    (D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop) (a' : Cd Bs p' L')
    (R' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Sec.{v, u} L' q h → Prop)
    (q : K.P) (h : K.le q p) (h' : K.le q p') : Prop :=
  EqBodyQ D D' R R' (fun q h h' => rel a a' q h h') (fun q h h' => eq a a' q h h') q h h'

/-- The relation of the sections of local elements of two quotients with the given components. -/
abbrev RelQB (D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop) (a : Cd Bs p L)
    (R : ∀ q (h : K.le q p), Sec.{v, u} L q h → Sec.{v, u} L q h → Prop)
    (D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop) (a' : Cd Bs p' L')
    (R' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Sec.{v, u} L' q h → Prop)
    {q : K.P} {h : K.le q p} {h' : K.le q p'} (z : Sec.{v, u} (LE.{v, u} L) q h)
    (z' : Sec.{v, u} (LE.{v, u} L') q h') : Prop :=
  LE.SR (QRel D D' R R' (fun q h h' => rel a a' q h h')) z z'

variable (a : Cd Bs p L) (a' : Cd Bs p' L') (a'' : Cd Bs p'' L'')

theorem eqQB_trans
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a b' c')
    (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p'') (E1 : EqQB D a R D' a' R' q h h')
    (E2 : EqQB D' a' R' D'' a'' R'' q h' h'') : EqQB D a R D'' a'' R'' q h h'' :=
  EqBodyQ.trans (r₁₂ := fun q h h' => rel a a' q h h') (r₂₃ := fun q h h' => rel a' a'' q h h')
    (r₁₃ := fun q h h' => rel a a'' q h h') (e₁₂ := fun q h h' => eq a a' q h h')
    (e₂₃ := fun q h h' => eq a' a'' q h h') (e₁₃ := fun q h h' => eq a a'' q h h')
    (fun t _ _ _ E12 E23 => (iha a' a'').eqT t _ _ _ E12 E23)
    (fun t _ _ _ _ _ _ E12 E23 R12 R23 => (iha a' a'').relT t _ _ _ _ _ _ E12 E23 R12 R23)
    (fun t _ _ _ _ _ _ E12 E13 R12 R13 => (iha a' a'').relE t _ _ _ _ _ _ E12 E13 R12 R13)
    (fun _ _ _ _ _ r w kw => rel_mono _ _ _ _ _ _ _ r w kw)
    (fun _ _ _ _ _ r w kw => rel_mono _ _ _ _ _ _ _ r w kw)
    (fun _ _ _ _ _ r w kw => rel_mono _ _ _ _ _ _ _ r w kw) E1 E2

theorem eqQB_euclid
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a b' c')
    (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p'') (E1 : EqQB D a R D' a' R' q h h')
    (E2 : EqQB D a R D'' a'' R'' q h h'') : EqQB D' a' R' D'' a'' R'' q h' h'' :=
  EqBodyQ.euclid (r₁₂ := fun q h h' => rel a a' q h h') (r₂₃ := fun q h h' => rel a' a'' q h h')
    (r₁₃ := fun q h h' => rel a a'' q h h') (e₁₂ := fun q h h' => eq a a' q h h')
    (e₂₃ := fun q h h' => eq a' a'' q h h') (e₁₃ := fun q h h' => eq a a'' q h h')
    (fun t _ _ _ E12 E13 => (iha a' a'').eqE t _ _ _ E12 E13)
    (fun t _ _ _ _ _ _ E12 E13 R12 R13 => (iha a' a'').relE t _ _ _ _ _ _ E12 E13 R12 R13)
    (fun t _ _ _ _ _ _ E12 E23 R12 R23 => (iha a' a'').relT t _ _ _ _ _ _ E12 E23 R12 R23)
    (fun _ _ _ _ _ r w kw => rel_mono _ _ _ _ _ _ _ r w kw)
    (fun _ _ _ _ _ r w kw => rel_mono _ _ _ _ _ _ _ r w kw)
    (fun _ _ _ _ _ r w kw => rel_mono _ _ _ _ _ _ _ r w kw) E1 E2

theorem quot_relE
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a b' c')
    (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p'') (z : Sec.{v, u} (LE.{v, u} L) q h)
    (z' : Sec.{v, u} (LE.{v, u} L') q h') (z'' : Sec.{v, u} (LE.{v, u} L'') q h'')
    (E1 : EqQB D a R D' a' R' q h h') (E2 : EqQB D a R D'' a'' R'' q h h'') (R1 : RelQB D a R D' a' R' z z')
    (R2 : RelQB D a R D'' a'' R'' z z'') : RelQB D' a' R' D'' a'' R'' z' z'' :=
  QRel.SR_euclid_eq (ra₁₂ := fun q h h' => rel a a' q h h') (ra₂₃ := fun q h h' => rel a' a'' q h h')
    (ra₁₃ := fun q h h' => rel a a'' q h h') (e₁₂ := fun q h h' => eq a a' q h h')
    (e₁₃ := fun q h h' => eq a a'' q h h')
    (fun t _ _ _ _ _ _ E12 E13 R12 R13 => (iha a' a'').relE t _ _ _ _ _ _ E12 E13 R12 R13)
    (fun _ _ _ _ _ r w kw => rel_mono _ _ _ _ _ _ _ r w kw)
    (fun _ _ _ _ _ r w kw => rel_mono _ _ _ _ _ _ _ r w kw) E1 E2 R1 R2

theorem quot_relT
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a b' c')
    (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p'') (z : Sec.{v, u} (LE.{v, u} L) q h)
    (z' : Sec.{v, u} (LE.{v, u} L') q h') (z'' : Sec.{v, u} (LE.{v, u} L'') q h'')
    (E1 : EqQB D a R D' a' R' q h h') (E2 : EqQB D' a' R' D'' a'' R'' q h' h'') (R1 : RelQB D a R D' a' R' z z')
    (R2 : RelQB D' a' R' D'' a'' R'' z' z'') : RelQB D a R D'' a'' R'' z z'' :=
  QRel.SR_trans_eq (ra₁₂ := fun q h h' => rel a a' q h h') (ra₂₃ := fun q h h' => rel a' a'' q h h')
    (ra₁₃ := fun q h h' => rel a a'' q h h') (e₁₂ := fun q h h' => eq a a' q h h')
    (e₂₃ := fun q h h' => eq a' a'' q h h')
    (fun t _ _ _ _ _ _ E12 E23 R12 R23 => (iha a' a'').relT t _ _ _ _ _ _ E12 E23 R12 R23)
    (fun _ _ _ _ _ r w kw => rel_mono _ _ _ _ _ _ _ r w kw)
    (fun _ _ _ _ _ r w kw => rel_mono _ _ _ _ _ _ _ r w kw) E1 E2 R1 R2

/-- The laws for three quotients. -/
theorem law_quot
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a b' c') :
    Law3 (.quot D a R) (.quot D' a' R') (.quot D'' a'' R'') :=
  ⟨fun q h h' h'' E1 E2 => eqQB_euclid a a' a'' iha q h h' h'' E1 E2,
    fun q h h' h'' E1 E2 => eqQB_trans a a' a'' iha q h h' h'' E1 E2,
    fun q h h' h'' z z' z'' E1 E2 R1 R2 => quot_relE a a' a'' iha q h h' h'' z z' z'' E1 E2 R1 R2,
    fun q h h' h'' z z' z'' E1 E2 R1 R2 => quot_relT a a' a'' iha q h h' h'' z z' z'' E1 E2 R1 R2⟩

end CoreQ

/-- The laws for three base codes. -/
theorem law_base {p p' p'' : K.P} (t : Bs.T p) (t' : Bs.T p') (t'' : Bs.T p'') :
    Law3 (Cd.base t) (Cd.base t') (Cd.base t'') :=
  ⟨fun _ _ _ _ E1 E2 => Bs.eE E1 E2, fun _ _ _ _ E1 E2 => Bs.eT E1 E2,
    fun _ _ _ _ _ _ _ E1 E2 R1 R2 => Bs.rE E1 E2 R1 R2, fun _ _ _ _ _ _ _ E1 E2 R1 R2 => Bs.rT E1 E2 R1 R2⟩

/-- The laws for three codes of proofs. -/
theorem law_prf {p p' p'' : K.P} (G : ∀ q, K.le q p → Prop) (G' : ∀ q, K.le q p' → Prop)
    (G'' : ∀ q, K.le q p'' → Prop) : Law3 (Cd.prf G : Cd Bs p _) (Cd.prf G' : Cd Bs p' _) (Cd.prf G'' : Cd Bs p'' _) :=
  ⟨fun _ _ _ _ E1 E2 => Loc.mono (fun _ _ H => ⟨fun g' => H.2.1 (H.1.2 g'), fun g'' => H.1.1 (H.2.2 g'')⟩)
      (Loc.and E1 E2),
    fun _ _ _ _ E1 E2 => Loc.mono (fun _ _ H => ⟨fun g => H.2.1 (H.1.1 g), fun g'' => H.1.2 (H.2.2 g'')⟩)
      (Loc.and E1 E2),
    fun _ _ _ _ _ _ _ _ _ R1 R2 => Loc.mono (fun _ _ H => ⟨H.1.2, H.2.2⟩) (Loc.and R1 R2),
    fun _ _ _ _ _ _ _ _ _ R1 R2 => Loc.mono (fun _ _ H => ⟨H.1.1, H.2.2⟩) (Loc.and R1 R2)⟩

/-- The laws for a triple with two different formers among its first codes: one hypothesis holds only where the
empty sieve covers. -/
local macro "law_bot" : tactic => `(tactic|
  (refine ⟨fun q h h' h'' E1 E2 => ?_, fun q h h' h'' E1 E2 => ?_, fun q h h' h'' x y z E1 E2 R1 R2 => ?_,
      fun q h h' h'' x y z E1 E2 R1 R2 => ?_⟩ <;>
    first
    | exact eq_of_bot _ _ _ _ _ E1
    | exact eq_of_bot _ _ _ _ _ E2
    | exact rel_of_bot _ _ _ _ _ _ _ E1
    | exact rel_of_bot _ _ _ _ _ _ _ E2))

/-- The laws for the triples whose first code is a base code. -/
theorem laws_base {p : K.P} (t : Bs.T p) :
    ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c : Cd Bs p'' L''), Law3 (Cd.base t) b c := by
    intro p' L' b
    induction b with
    | base t' =>
      intro p'' L'' c
      induction c with
      | base t'' => exact law_base t t' t''
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | pi _ _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | sigma _ _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | prf _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | w _ _ _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | quot _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | glue C ψ ih => exact fun c => Law3.of_pieces _ _ _ fun _ _ _ s ks β _ _ _ => ih s ks β _

/-- The laws for the triples whose first code is a product, from the laws of its components. -/
theorem laws_pi {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} (D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop)
    {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
    (a₁ : Cd Bs p L) (b₁ : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d))
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a₁ b' c')
    (ihb : ∀ q h x d {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 (b₁ q h x d) b' c') :
    ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c : Cd Bs p'' L''), Law3 (Cd.pi D a₁ b₁) b c := by
    intro p' L' b
    induction b with
    | base t' =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | pi D' a' b' _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi D'' a'' b'' _ _ => exact law_pi a₁ b₁ a' b' a'' b'' iha ihb
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | sigma _ _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | prf _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | w _ _ _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | quot _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | glue C ψ ih => exact fun c => Law3.of_pieces _ _ _ fun _ _ _ s ks β _ _ _ => ih s ks β _

/-- The laws for the triples whose first code is a sum, from the laws of its components. -/
theorem laws_sigma {p : K.P} {L : ∀ q, K.le q p → Type (max v u)}
    (D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop)
    {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
    (a₁ : Cd Bs p L) (b₁ : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d))
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a₁ b' c')
    (ihb : ∀ q h x d {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 (b₁ q h x d) b' c') :
    ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c : Cd Bs p'' L''), Law3 (Cd.sigma D a₁ b₁) b c := by
    intro p' L' b
    induction b with
    | base t' =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | pi _ _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | sigma D' a' b' _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma D'' a'' b'' _ _ => exact law_sigma a₁ b₁ a' b' a'' b'' iha ihb
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | prf _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | w _ _ _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | quot _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | glue C ψ ih => exact fun c => Law3.of_pieces _ _ _ fun _ _ _ s ks β _ _ _ => ih s ks β _

/-- The laws for the triples whose first code is a code of proofs. -/
theorem laws_prf {p : K.P} (G : ∀ q, K.le q p → Prop) :
    ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c : Cd Bs p'' L''), Law3 (Cd.prf G : Cd Bs p _) b c := by
    intro p' L' b
    induction b with
    | base t' =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | pi _ _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | sigma _ _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | prf G' =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf G'' => exact law_prf G G' G''
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | w _ _ _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | quot _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | glue C ψ ih => exact fun c => Law3.of_pieces _ _ _ fun _ _ _ s ks β _ _ _ => ih s ks β _

/-- The laws for the triples whose first code is a W-type, from the laws of its components. -/
theorem laws_w {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} (D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop)
    {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
    (a₁ : Cd Bs p L) (b₁ : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d))
    (E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
      Sec.{v, u} (M q h x d) s k → Prop)
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a₁ b' c')
    (ihb : ∀ q h x d {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 (b₁ q h x d) b' c') :
    ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c : Cd Bs p'' L''), Law3 (Cd.w D a₁ b₁ E) b c := by
    intro p' L' b
    induction b with
    | base t' =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | pi _ _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | sigma _ _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | prf _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | w D' a' b' E' _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w D'' a'' b'' E'' _ _ => exact law_w a₁ b₁ a' b' a'' b'' iha ihb
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | quot _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | glue C ψ ih => exact fun c => Law3.of_pieces _ _ _ fun _ _ _ s ks β _ _ _ => ih s ks β _

/-- The laws for the triples whose first code is a quotient, from the laws of the underlying code. -/
theorem laws_quot {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} (D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop)
    (a₁ : Cd Bs p L) (R : ∀ q (h : K.le q p), Sec.{v, u} L q h → Sec.{v, u} L q h → Prop)
    (iha : ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b' : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c' : Cd Bs p'' L''), Law3 a₁ b' c') :
    ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c : Cd Bs p'' L''), Law3 (Cd.quot D a₁ R) b c := by
    intro p' L' b
    induction b with
    | base t' =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | pi _ _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | sigma _ _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | prf _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | w _ _ _ _ _ _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot _ _ _ _ => law_bot
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | quot D' a' R' _ =>
      intro p'' L'' c
      induction c with
      | base t'' => law_bot
      | pi _ _ _ _ _ => law_bot
      | sigma _ _ _ _ _ => law_bot
      | prf _ => law_bot
      | w _ _ _ _ _ _ => law_bot
      | quot D'' a'' R'' _ => exact law_quot a₁ a' a'' iha
      | glue C χ ih => exact Law3.of_pieces _ _ _ fun _ _ _ _ _ _ s ks γ => ih s ks γ
    | glue C ψ ih => exact fun c => Law3.of_pieces _ _ _ fun _ _ _ s ks β _ _ _ => ih s ks β _

/-- Both relations are Euclidean and transitive, for all codes with gluing, at all stages. -/
theorem laws {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} (a : Cd Bs p L) :
    ∀ {p' : K.P} {L' : ∀ q, K.le q p' → Type (max v u)} (b : Cd Bs p' L') {p'' : K.P}
      {L'' : ∀ q, K.le q p'' → Type (max v u)} (c : Cd Bs p'' L''), Law3 a b c := by
  induction a with
  | base t => exact laws_base t
  | pi D a₁ b₁ iha ihb => exact laws_pi D a₁ b₁ iha ihb
  | sigma D a₁ b₁ iha ihb => exact laws_sigma D a₁ b₁ iha ihb
  | prf G => exact laws_prf G
  | w D a₁ b₁ E iha ihb => exact laws_w D a₁ b₁ E iha ihb
  | quot D a₁ R iha => exact laws_quot D a₁ R iha
  | glue C φ ih =>
    intro p' L' b p'' L'' c
    exact Law3.of_pieces (.glue C φ) b c fun s ks α _ _ _ _ _ _ => ih s ks α _ _

/-! ### The partial equivalence relations -/

section Per

variable {p p' p'' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {L'' : ∀ q, K.le q p'' → Type (max v u)} (a : Cd Bs p L) (b : Cd Bs p' L') (c : Cd Bs p'' L'') {q : K.P}
  {h : K.le q p} {h' : K.le q p'} {h'' : K.le q p''}

theorem eq_symm (H : eq a b q h h') : eq b a q h' h :=
  (eq_symm_iff a b q h h').1 H

theorem eq_trans (H : eq a b q h h') (H' : eq b c q h' h'') : eq a c q h h'' :=
  (laws a b c).eqT q h h' h'' H H'

theorem eq_left (H : eq a b q h h') : eq a a q h h :=
  eq_trans a b a H (eq_symm a b H)

theorem eq_right (H : eq a b q h h') : eq b b q h' h' :=
  (laws a b b).eqE q h h' h' H H

theorem rel_symm {x y} (R : rel a b q h h' x y) : rel b a q h' h y x :=
  (rel_symm_iff a b q h h' x y).1 R

theorem rel_trans {x y z} (H : eq a b q h h') (H' : eq b c q h' h'') (R : rel a b q h h' x y)
    (R' : rel b c q h' h'' y z) : rel a c q h h'' x z :=
  (laws a b c).relT q h h' h'' x y z H H' R R'

theorem rel_left {x y} (H : eq a b q h h') (R : rel a b q h h' x y) : rel a a q h h x x :=
  rel_trans a b a H (eq_symm a b H) R (rel_symm a b R)

theorem rel_right {x y} (H : eq a b q h h') (R : rel a b q h h' x y) : rel b b q h' h' y y :=
  (laws a b b).relE q h h' h' x y y H H R R

end Per

end Cd

end Sheaf.Glue
