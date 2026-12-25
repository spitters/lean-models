/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.Basic

/-!
# The trees of the W-type of sheaves

Let `K` be a preorder with a topology. The W-type of sheaves is not the stagewise W-type: the shapes of the branches
of two trees agree only on a cover, so a compatible family of trees over a cover has no amalgamation built from nodes.
The trees of this file have a second constructor, the gluing of a family of trees over a cover; the cover is data.

A signature is a family `L` of local values of shapes below a stage `p`, a domain predicate `D` on the raw shapes, a
family `M` of local values of positions over the shapes of the domain and a domain predicate `E` on the raw positions.
The relation of two trees takes the relation of shapes `RA` and the relation of positions `RB` of two signatures as
parameters.

* `Tr`: the trees at a stage. `Tr.sup x d f` is a node with the shape `x` and a subtree for every position at every
  later stage; `Tr.gn C c` is the gluing of the trees `c` over the cover `C`.
* `NR`: the relation of two trees at a stage below both, by recursion on the first tree and then on the second. Every
  clause holds on a cover and compares a stage with a later stage in both directions. `SR`: the relation of two raw
  sections of trees.
* `NR_mono`, `NR_loc`, `NR_symm`, `SR_mono`, `SR_loc`, `SR_symm`: the relations are stable under restriction, have
  local character and are symmetric, for all raw trees and all relations of shapes and positions.
* `EqBodyW`: the body of the equality of two codes of W-types, from the relations and the equalities of the
  components. It contains the totality of the relation of positions at related shapes. It is symmetric and
  transitive when its components are (`EqBodyW.symm`, `EqBodyW.trans`).
* `NR_trans`, `NR_euclid`, `SR_trans`, `SR_euclid`: the relations of raw trees are transitive and Euclidean when the
  relation of shapes composes, the relation of positions is Euclidean at related shapes and is total.
* `elN`, `elS`: the elements, hereditarily coherent trees and sections. `TrPer`: the relation of the trees of one
  signature is symmetric and transitive below a stage. `glS`: the amalgamation of a compatible family of sections
  over a cover (`glS_el`, `glS_spec`). `supS`: the node on sections (`supS_el`, `supS_SR`).
* `castT`, `castS`: the cast of a tree and of a section along a map of shapes and a map of positions in the other
  direction (`castT_NR`, `castT_el`, `castS_SR`, `castS_el`).
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K]

/-! ## Trees -/

section Def

variable {p : K.P} (L : ∀ q, K.le q p → Type (max v u)) (D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop)
  (M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u))
  (E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u} (M q h x d) s k → Prop)

/-- Trees at a stage: a node with a shape and a subtree for every position at every later stage, or the gluing
of trees over a cover. -/
inductive Tr : (q : K.P) → K.le q p → Type (max v u) where
  /-- A node: a shape of the domain and a subtree for every position of the domain at every later stage. -/
  | sup {q : K.P} {h : K.le q p} (x : Sec.{v, u} L q h) (d : D q h x)
      (f : ∀ s (k : K.le s q) (y : Sec.{v, u} (M q h x d) s k), E q h x d s k y → Tr s (K.trans k h)) : Tr q h
  /-- The gluing of a family of trees over a cover. -/
  | gn {q : K.P} {h : K.le q p} (C : Cover K q) (c : ∀ s (k : K.le s q), C.C s k → Tr s (K.trans k h)) : Tr q h

end Def

/-- The relations of the raw shapes of two signatures, at the stages below both. -/
abbrev ShapeRel {p p' : K.P} (L : ∀ q, K.le q p → Type (max v u)) (L' : ∀ q, K.le q p' → Type (max v u)) : Type _ :=
  ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u} L t k → Sec.{v, u} L' t k' → Prop

/-- The relations of the raw positions of two shapes of two signatures, at the stages below both shapes. -/
abbrev PosRel {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
    {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop} {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
    (M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u))
    (M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)) : Type _ :=
  ∀ s (hs : K.le s p) (x : Sec.{v, u} L s hs) (d : D s hs x) s' (hs' : K.le s' p') (x' : Sec.{v, u} L' s' hs')
    (d' : D' s' hs' x') t (k : K.le t s) (k' : K.le t s'),
    Sec.{v, u} (M s hs x d) t k → Sec.{v, u} (M' s' hs' x' d') t k' → Prop

/-- The converse of a relation of shapes. -/
@[reducible] def ShapeRel.conv {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)}
    {L' : ∀ q, K.le q p' → Type (max v u)} (RA : ShapeRel.{v, u} L L') : ShapeRel.{v, u} L' L :=
  fun t k' k x' x => RA t k k' x x'

/-- The converse of a relation of positions. -/
@[reducible] def PosRel.conv {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)}
    {L' : ∀ q, K.le q p' → Type (max v u)}
    {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop} {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
    {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
    {M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)}
    (RB : PosRel.{v, u} M M') : PosRel.{v, u} M' M :=
  fun s' hs' x' d' s hs x d t k' k y' y => RB s hs x d s' hs' x' d' t k k' y y'

/-! ## The relation of trees -/

section Rel

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u} (M q h x d) s k → Prop}
  {L' : ∀ q, K.le q p' → Type (max v u)} {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
  {M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)}
  {E' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x) s (k : K.le s q),
    Sec.{v, u} (M' q h x d) s k → Prop}

/-- The relation of a node with a tree, from the relations of its subtrees with a tree. Two nodes are related at `t`
when, on a cover of `t`, their shapes are related and their subtrees at a stage and at a later stage are related at
related positions, in both directions. A node is related to a gluing when, on a cover, it is related to the members
of the gluing. -/
def NRsup (RA : ShapeRel.{v, u} L L') (RB : PosRel.{v, u} M M') {s : K.P} {hs : K.le s p}
    (x : Sec.{v, u} L s hs) (d : D s hs x)
    (nf : ∀ u (k : K.le u s) (y : Sec.{v, u} (M s hs x d) u k), E s hs x d u k y → ∀ {s' : K.P}
      {hs' : K.le s' p'}, Tr L' D' M' E' s' hs' → ∀ t, K.le t u → K.le t s' → Prop) :
    {s' : K.P} → {hs' : K.le s' p'} → Tr L' D' M' E' s' hs' → (t : K.P) → K.le t s → K.le t s' → Prop
  | s', hs', .sup x' d' f', t, kt, kt' => Loc t (fun u ku =>
      RA u (K.trans (K.trans ku kt) hs) (K.trans (K.trans ku kt') hs') (rs x (K.trans ku kt))
        (rs x' (K.trans ku kt')) ∧
      ∀ w (kw : K.le w u),
        (∀ (y : Sec.{v, u} (M s hs x d) u (K.trans ku kt))
            (y' : Sec.{v, u} (M' s' hs' x' d') w (K.trans kw (K.trans ku kt')))
            (e : E s hs x d u _ y) (e' : E' s' hs' x' d' w _ y'),
          RB s hs x d s' hs' x' d' w (K.trans kw (K.trans ku kt)) (K.trans kw (K.trans ku kt')) (rs y kw) y' →
          nf u _ y e (f' w _ y' e') w kw (K.refl w)) ∧
        (∀ (y : Sec.{v, u} (M s hs x d) w (K.trans kw (K.trans ku kt)))
            (y' : Sec.{v, u} (M' s' hs' x' d') u (K.trans ku kt'))
            (e : E s hs x d w _ y) (e' : E' s' hs' x' d' u _ y'),
          RB s hs x d s' hs' x' d' w (K.trans kw (K.trans ku kt)) (K.trans kw (K.trans ku kt')) y (rs y' kw) →
          nf w _ y e (f' u _ y' e') w (K.refl w) kw))
  | _, _, .gn C' c', t, kt, kt' => Loc t (fun u ku => ∀ m' : C'.C u (K.trans ku kt'),
      NRsup RA RB x d nf (c' u _ m') u (K.trans ku kt) (K.refl u))

/-- The relation of a gluing with a tree, from the relations of its members with a tree. A gluing is related to a
node when, on a cover, its members are related to the node. Two gluings are related when, on a cover, their members
at a stage and at a later stage are related, in both directions. -/
def NRgn {s : K.P} (C : Cover K s)
    (nc : ∀ u (k : K.le u s), C.C u k → ∀ {s' : K.P} {hs' : K.le s' p'}, Tr L' D' M' E' s' hs' →
      ∀ t, K.le t u → K.le t s' → Prop) :
    {s' : K.P} → {hs' : K.le s' p'} → Tr L' D' M' E' s' hs' → (t : K.P) → K.le t s → K.le t s' → Prop
  | _, _, .sup x' d' f', t, kt, kt' => Loc t (fun u ku => ∀ m : C.C u (K.trans ku kt),
      nc u _ m (.sup x' d' f') u (K.refl u) (K.trans ku kt'))
  | _, _, .gn C' c', t, kt, kt' => Loc t (fun u ku => ∀ w (kw : K.le w u),
      (∀ (m : C.C u (K.trans ku kt)) (m' : C'.C w (K.trans kw (K.trans ku kt'))),
        nc u _ m (c' w _ m') w kw (K.refl w)) ∧
      (∀ (m : C.C w (K.trans kw (K.trans ku kt))) (m' : C'.C u (K.trans ku kt')),
        nc w _ m (c' u _ m') w (K.refl w) kw))

/-- The relation of two trees at a stage `t` below the stages of both: by recursion on the first tree and then on the
second. -/
def NR (RA : ShapeRel.{v, u} L L') (RB : PosRel.{v, u} M M') : {s : K.P} → {hs : K.le s p} → Tr L D M E s hs →
    {s' : K.P} → {hs' : K.le s' p'} → Tr L' D' M' E' s' hs' → (t : K.P) → K.le t s → K.le t s' → Prop
  | _, _, .sup x d f, _, _, τ' => NRsup RA RB x d (fun u k y e {_ _} τ'' => NR RA RB (f u k y e) τ'') τ'
  | _, _, .gn C c, _, _, τ' => NRgn C (fun u k m {_ _} τ'' => NR RA RB (c u k m) τ'') τ'

/-- The relation of two raw sections of trees at a stage: on a cover, the trees at a stage and at a later stage are
related, in both directions. -/
def SR (RA : ShapeRel.{v, u} L L') (RB : PosRel.{v, u} M M') :
    ShapeRel.{v, u} (Tr L D M E) (Tr L' D' M' E') :=
  fun q _ _ z z' => Loc q (fun s k => ∀ t (kt : K.le t s),
    NR RA RB (z s k) (z' t (K.trans kt k)) t kt (K.refl t) ∧
    NR RA RB (z t (K.trans kt k)) (z' s k) t (K.refl t) kt)

/-! ### The clauses -/

section Clauses

variable (RA : ShapeRel.{v, u} L L') (RB : PosRel.{v, u} M M') {s s' : K.P} {hs : K.le s p} {hs' : K.le s' p'}

/-- Two nodes. -/
theorem NR_sup_sup (x : Sec.{v, u} L s hs) (d : D s hs x)
    (f : ∀ u (k : K.le u s) (y : Sec.{v, u} (M s hs x d) u k), E s hs x d u k y → Tr L D M E u (K.trans k hs))
    (x' : Sec.{v, u} L' s' hs') (d' : D' s' hs' x')
    (f' : ∀ u (k : K.le u s') (y : Sec.{v, u} (M' s' hs' x' d') u k), E' s' hs' x' d' u k y →
      Tr L' D' M' E' u (K.trans k hs'))
    (t : K.P) (kt : K.le t s) (kt' : K.le t s') :
    NR RA RB (.sup x d f) (.sup x' d' f') t kt kt' ↔ Loc t (fun u ku =>
      RA u (K.trans (K.trans ku kt) hs) (K.trans (K.trans ku kt') hs') (rs x (K.trans ku kt))
        (rs x' (K.trans ku kt')) ∧
      ∀ w (kw : K.le w u),
        (∀ (y : Sec.{v, u} (M s hs x d) u (K.trans ku kt))
            (y' : Sec.{v, u} (M' s' hs' x' d') w (K.trans kw (K.trans ku kt')))
            (e : E s hs x d u _ y) (e' : E' s' hs' x' d' w _ y'),
          RB s hs x d s' hs' x' d' w (K.trans kw (K.trans ku kt)) (K.trans kw (K.trans ku kt')) (rs y kw) y' →
          NR RA RB (f u _ y e) (f' w _ y' e') w kw (K.refl w)) ∧
        (∀ (y : Sec.{v, u} (M s hs x d) w (K.trans kw (K.trans ku kt)))
            (y' : Sec.{v, u} (M' s' hs' x' d') u (K.trans ku kt'))
            (e : E s hs x d w _ y) (e' : E' s' hs' x' d' u _ y'),
          RB s hs x d s' hs' x' d' w (K.trans kw (K.trans ku kt)) (K.trans kw (K.trans ku kt')) y (rs y' kw) →
          NR RA RB (f w _ y e) (f' u _ y' e') w (K.refl w) kw)) :=
  Iff.rfl

/-- A node and a gluing. -/
theorem NR_sup_gn (x : Sec.{v, u} L s hs) (d : D s hs x)
    (f : ∀ u (k : K.le u s) (y : Sec.{v, u} (M s hs x d) u k), E s hs x d u k y → Tr L D M E u (K.trans k hs))
    (C' : Cover K s') (c' : ∀ u (k : K.le u s'), C'.C u k → Tr L' D' M' E' u (K.trans k hs'))
    (t : K.P) (kt : K.le t s) (kt' : K.le t s') :
    NR RA RB (.sup x d f) (.gn C' c' : Tr L' D' M' E' s' hs') t kt kt' ↔
    Loc t (fun u ku => ∀ m' : C'.C u (K.trans ku kt'),
      NR RA RB (.sup x d f) (c' u _ m') u (K.trans ku kt) (K.refl u)) :=
  Iff.rfl

/-- A gluing and a node. -/
theorem NR_gn_sup (C : Cover K s) (c : ∀ u (k : K.le u s), C.C u k → Tr L D M E u (K.trans k hs))
    (x' : Sec.{v, u} L' s' hs') (d' : D' s' hs' x')
    (f' : ∀ u (k : K.le u s') (y : Sec.{v, u} (M' s' hs' x' d') u k), E' s' hs' x' d' u k y →
      Tr L' D' M' E' u (K.trans k hs'))
    (t : K.P) (kt : K.le t s) (kt' : K.le t s') :
    NR RA RB (.gn C c : Tr L D M E s hs) (.sup x' d' f') t kt kt' ↔
    Loc t (fun u ku => ∀ m : C.C u (K.trans ku kt),
      NR RA RB (c u _ m) (.sup x' d' f') u (K.refl u) (K.trans ku kt')) :=
  Iff.rfl

/-- Two gluings. -/
theorem NR_gn_gn (C : Cover K s) (c : ∀ u (k : K.le u s), C.C u k → Tr L D M E u (K.trans k hs))
    (C' : Cover K s') (c' : ∀ u (k : K.le u s'), C'.C u k → Tr L' D' M' E' u (K.trans k hs'))
    (t : K.P) (kt : K.le t s) (kt' : K.le t s') :
    NR RA RB (.gn C c : Tr L D M E s hs) (.gn C' c' : Tr L' D' M' E' s' hs') t kt kt' ↔
    Loc t (fun u ku => ∀ w (kw : K.le w u),
      (∀ (m : C.C u (K.trans ku kt)) (m' : C'.C w (K.trans kw (K.trans ku kt'))),
        NR RA RB (c u _ m) (c' w _ m') w kw (K.refl w)) ∧
      (∀ (m : C.C w (K.trans kw (K.trans ku kt))) (m' : C'.C u (K.trans ku kt')),
        NR RA RB (c w _ m) (c' u _ m') w (K.refl w) kw)) :=
  Iff.rfl

end Clauses

/-! ### Restriction, local character, symmetry -/

/-- The relation of trees is stable under restriction. -/
theorem NR_mono (RA : ShapeRel.{v, u} L L') (RB : PosRel.{v, u} M M') {s : K.P} {hs : K.le s p}
    (τ : Tr L D M E s hs) {s' : K.P} {hs' : K.le s' p'} (τ' : Tr L' D' M' E' s' hs') (t : K.P) (kt : K.le t s)
    (kt' : K.le t s') (H : NR RA RB τ τ' t kt kt') (u : K.P) (ku : K.le u t) :
    NR RA RB τ τ' u (K.trans ku kt) (K.trans ku kt') := by
  cases τ with
  | sup x d f =>
    cases τ' with
    | sup x' d' f' => exact Loc.res H u ku
    | gn C' c' => exact Loc.res H u ku
  | gn C c =>
    cases τ' with
    | sup x' d' f' => exact Loc.res H u ku
    | gn C' c' => exact Loc.res H u ku

/-- The relation of trees has local character. -/
theorem NR_loc (RA : ShapeRel.{v, u} L L') (RB : PosRel.{v, u} M M') {s : K.P} {hs : K.le s p}
    (τ : Tr L D M E s hs) {s' : K.P} {hs' : K.le s' p'} (τ' : Tr L' D' M' E' s' hs') (t : K.P) (kt : K.le t s)
    (kt' : K.le t s') (H : Loc t (fun u ku => NR RA RB τ τ' u (K.trans ku kt) (K.trans ku kt'))) :
    NR RA RB τ τ' t kt kt' := by
  cases τ with
  | sup x d f =>
    cases τ' with
    | sup x' d' f' => exact Loc.join H
    | gn C' c' => exact Loc.join H
  | gn C c =>
    cases τ' with
    | sup x' d' f' => exact Loc.join H
    | gn C' c' => exact Loc.join H

/-- The converse of the relation of trees is the relation of trees for the converse relations. -/
theorem NR_conv (RA : ShapeRel.{v, u} L L') (RB : PosRel.{v, u} M M') :
    ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) {s' : K.P} {hs' : K.le s' p'} (τ' : Tr L' D' M' E' s' hs')
      (t : K.P) (kt : K.le t s) (kt' : K.le t s'),
      NR RA RB τ τ' t kt kt' → NR RA.conv RB.conv τ' τ t kt' kt := by
  intro s hs τ
  induction τ with
  | sup x d f ih =>
    intro s' hs' τ'
    induction τ' with
    | sup x' d' f' _ =>
      exact fun t kt kt' H => Loc.mono (fun u ku G => ⟨G.1, fun w kw =>
        ⟨fun y' y e' e r => ih _ _ _ _ _ _ _ _ ((G.2 w kw).2 y y' e e' r),
          fun y' y e' e r => ih _ _ _ _ _ _ _ _ ((G.2 w kw).1 y y' e e' r)⟩⟩) H
    | gn C' c' ih' =>
      exact fun t kt kt' H => Loc.mono (fun u ku G m' => ih' u _ m' u _ _ (G m')) H
  | gn C c ih =>
    intro s' hs' τ'
    cases τ' with
    | sup x' d' f' => exact fun t kt kt' H => Loc.mono (fun u ku G m => ih u _ m (.sup x' d' f') u _ _ (G m)) H
    | gn C' c' =>
      exact fun t kt kt' H => Loc.mono (fun u ku G w kw =>
        ⟨fun m' m => ih _ _ m _ _ _ _ ((G w kw).2 m m'), fun m' m => ih _ _ m _ _ _ _ ((G w kw).1 m m')⟩) H

/-- The relation of trees is symmetric. -/
theorem NR_symm (RA : ShapeRel.{v, u} L L') (RB : PosRel.{v, u} M M') {s : K.P} {hs : K.le s p}
    (τ : Tr L D M E s hs) {s' : K.P} {hs' : K.le s' p'} (τ' : Tr L' D' M' E' s' hs') (t : K.P) (kt : K.le t s)
    (kt' : K.le t s') : NR RA RB τ τ' t kt kt' ↔ NR RA.conv RB.conv τ' τ t kt' kt :=
  ⟨NR_conv RA RB τ τ' t kt kt', NR_conv RA.conv RB.conv τ' τ t kt' kt⟩

/-- The relation of sections is stable under restriction. -/
theorem SR_mono (RA : ShapeRel.{v, u} L L') (RB : PosRel.{v, u} M M') {q : K.P} {h : K.le q p} {h' : K.le q p'}
    {z : Sec.{v, u} (Tr L D M E) q h} {z' : Sec.{v, u} (Tr L' D' M' E') q h'} (H : SR RA RB q h h' z z')
    (s : K.P) (k : K.le s q) : SR RA RB s (K.trans k h) (K.trans k h') (rs z k) (rs z' k) :=
  Loc.res H s k

/-- The relation of sections has local character. -/
theorem SR_loc (RA : ShapeRel.{v, u} L L') (RB : PosRel.{v, u} M M') {q : K.P} {h : K.le q p} {h' : K.le q p'}
    {z : Sec.{v, u} (Tr L D M E) q h} {z' : Sec.{v, u} (Tr L' D' M' E') q h'}
    (H : Loc q (fun s k => SR RA RB s (K.trans k h) (K.trans k h') (rs z k) (rs z' k))) : SR RA RB q h h' z z' :=
  Loc.join H

/-- The converse of the relation of sections is the relation of sections for the converse relations. -/
theorem SR_conv (RA : ShapeRel.{v, u} L L') (RB : PosRel.{v, u} M M') {q : K.P} {h : K.le q p} {h' : K.le q p'}
    {z : Sec.{v, u} (Tr L D M E) q h} {z' : Sec.{v, u} (Tr L' D' M' E') q h'} (H : SR RA RB q h h' z z') :
    SR RA.conv RB.conv q h' h z' z :=
  Loc.mono (fun _ _ G t kt => ⟨NR_conv RA RB _ _ _ _ _ (G t kt).2, NR_conv RA RB _ _ _ _ _ (G t kt).1⟩) H

/-- The relation of sections is symmetric. -/
theorem SR_symm (RA : ShapeRel.{v, u} L L') (RB : PosRel.{v, u} M M') {q : K.P} {h : K.le q p} {h' : K.le q p'}
    (z : Sec.{v, u} (Tr L D M E) q h) (z' : Sec.{v, u} (Tr L' D' M' E') q h') :
    SR RA RB q h h' z z' ↔ SR RA.conv RB.conv q h' h z' z :=
  ⟨SR_conv RA RB, SR_conv RA.conv RB.conv⟩

end Rel

/-! ## The equality of two codes of W-types -/

/-- The equality at `q` of two codes of W-types, from the relation and the equality of the codes of shapes and the
relation and the equality of the codes of positions. At every stage `t` of a cover of `q`: the codes of shapes are
equal; at two shapes whose restrictions to `t` are related the codes of positions are equal at `t`, and every
position of each shape is related, on a cover of `t`, to a position of the other; every shape of each domain is
related, on a cover of `t`, to a shape of the other.

The shapes and the positions are at any stages above `t` and are restricted to `t`, where the equality of two
products has a stage and a later stage: the relation of two trees compares two nodes at any stage below the stages of
both. -/
def EqBodyW {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
    (D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop) (D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop)
    {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
    {M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)}
    (E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
      Sec.{v, u} (M q h x d) s k → Prop)
    (E' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x) s (k : K.le s q),
      Sec.{v, u} (M' q h x d) s k → Prop)
    (r : ShapeRel.{v, u} L L') (e : (q : K.P) → K.le q p → K.le q p' → Prop)
    (eb : (s : K.P) → (hs : K.le s p) → (x : Sec.{v, u} L s hs) → D s hs x → (s' : K.P) → (hs' : K.le s' p') →
      (x' : Sec.{v, u} L' s' hs') → D' s' hs' x' → (t : K.P) → K.le t s → K.le t s' → Prop)
    (rb : PosRel.{v, u} M M') (q : K.P) (h : K.le q p) (h' : K.le q p') : Prop :=
  Loc q (fun t k => e t (K.trans k h) (K.trans k h') ∧
    (∀ s (hs : K.le s p) (x : Sec.{v, u} L s hs) (d : D s hs x) s' (hs' : K.le s' p')
        (x' : Sec.{v, u} L' s' hs') (d' : D' s' hs' x') (kt : K.le t s) (kt' : K.le t s'),
      r t (K.trans kt hs) (K.trans kt' hs') (rs x kt) (rs x' kt') →
      eb s hs x d s' hs' x' d' t kt kt' ∧
      (∀ u (ku : K.le u s) (ktu : K.le t u) (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y →
        Loc t (fun w kw => ∃ y' : Sec.{v, u} (M' s' hs' x' d') w (K.trans kw kt'), E' s' hs' x' d' w _ y' ∧
          rb s hs x d s' hs' x' d' w (K.trans kw kt) (K.trans kw kt') (rs y (K.trans kw ktu)) y')) ∧
      (∀ u (ku : K.le u s') (ktu : K.le t u) (y' : Sec.{v, u} (M' s' hs' x' d') u ku), E' s' hs' x' d' u ku y' →
        Loc t (fun w kw => ∃ y : Sec.{v, u} (M s hs x d) w (K.trans kw kt), E s hs x d w _ y ∧
          rb s hs x d s' hs' x' d' w (K.trans kw kt) (K.trans kw kt') y (rs y' (K.trans kw ktu))))) ∧
    (∀ s (hs : K.le s p) (x : Sec.{v, u} L s hs), D s hs x → ∀ kt : K.le t s, Loc t (fun w kw =>
      ∃ x' : Sec.{v, u} L' w (K.trans kw (K.trans k h')), D' w _ x' ∧
        r w (K.trans kw (K.trans k h)) (K.trans kw (K.trans k h')) (rs x (K.trans kw kt)) x')) ∧
    (∀ s' (hs' : K.le s' p') (x' : Sec.{v, u} L' s' hs'), D' s' hs' x' → ∀ kt' : K.le t s', Loc t (fun w kw =>
      ∃ x : Sec.{v, u} L w (K.trans kw (K.trans k h)), D w _ x ∧
        r w (K.trans kw (K.trans k h)) (K.trans kw (K.trans k h')) x (rs x' (K.trans kw kt')))))

section EqBodyW

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u} (M q h x d) s k → Prop}
  {L' : ∀ q, K.le q p' → Type (max v u)} {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
  {M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)}
  {E' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x) s (k : K.le s q),
    Sec.{v, u} (M' q h x d) s k → Prop}
  {r : ShapeRel.{v, u} L L'} {e : (q : K.P) → K.le q p → K.le q p' → Prop}
  {eb : (s : K.P) → (hs : K.le s p) → (x : Sec.{v, u} L s hs) → D s hs x → (s' : K.P) → (hs' : K.le s' p') →
    (x' : Sec.{v, u} L' s' hs') → D' s' hs' x' → (t : K.P) → K.le t s → K.le t s' → Prop}
  {rb : PosRel.{v, u} M M'}

/-- The equality of two codes of W-types is stable under restriction. -/
theorem EqBodyW.mono {q : K.P} {h : K.le q p} {h' : K.le q p'} (H : EqBodyW D D' E E' r e eb rb q h h')
    (s : K.P) (k : K.le s q) : EqBodyW D D' E E' r e eb rb s (K.trans k h) (K.trans k h') :=
  Loc.res H s k

/-- The equality of two codes of W-types has local character. -/
theorem EqBodyW.loc {q : K.P} {h : K.le q p} {h' : K.le q p'}
    (H : Loc q (fun s k => EqBodyW D D' E E' r e eb rb s (K.trans k h) (K.trans k h'))) :
    EqBodyW D D' E E' r e eb rb q h h' :=
  Loc.join H

/-- The body of the equality of two codes of W-types is symmetric when its components are. -/
theorem EqBodyW.symm {r' : ShapeRel.{v, u} L' L} {e' : (q : K.P) → K.le q p' → K.le q p → Prop}
    {eb' : (s' : K.P) → (hs' : K.le s' p') → (x' : Sec.{v, u} L' s' hs') → D' s' hs' x' → (s : K.P) →
      (hs : K.le s p) → (x : Sec.{v, u} L s hs) → D s hs x → (t : K.P) → K.le t s' → K.le t s → Prop}
    {rb' : PosRel.{v, u} M' M}
    (hr : ∀ q h h' x x', r q h h' x x' ↔ r' q h' h x' x) (he : ∀ q h h', e q h h' → e' q h' h)
    (hb : ∀ s hs x d s' hs' x' d' t k k', eb s hs x d s' hs' x' d' t k k' → eb' s' hs' x' d' s hs x d t k' k)
    (hrb : ∀ s hs x d s' hs' x' d' t k k' y y', rb s hs x d s' hs' x' d' t k k' y y' →
      rb' s' hs' x' d' s hs x d t k' k y' y)
    {q : K.P} {h : K.le q p} {h' : K.le q p'} (H : EqBodyW D D' E E' r e eb rb q h h') :
    EqBodyW D' D E' E r' e' eb' rb' q h' h :=
  Loc.mono (fun _ _ H =>
    ⟨he _ _ _ H.1,
      fun s' hs' x' d' s hs x d kt' kt rr =>
        have A := H.2.1 s hs x d s' hs' x' d' kt kt' ((hr _ _ _ _ _).2 rr)
        ⟨hb _ _ _ _ _ _ _ _ _ _ _ A.1,
          fun u ku ktu y' e' => Loc.mono (fun _ _ ⟨y, ey, ry⟩ => ⟨y, ey, hrb _ _ _ _ _ _ _ _ _ _ _ _ _ ry⟩)
            (A.2.2 u ku ktu y' e'),
          fun u ku ktu y ey => Loc.mono (fun _ _ ⟨y', e', ry⟩ => ⟨y', e', hrb _ _ _ _ _ _ _ _ _ _ _ _ _ ry⟩)
            (A.2.1 u ku ktu y ey)⟩,
      fun s' hs' x' d' kt' => Loc.mono (fun _ _ ⟨x, d, rr⟩ => ⟨x, d, (hr _ _ _ _ _).1 rr⟩)
        (H.2.2.2 s' hs' x' d' kt'),
      fun s hs x d kt => Loc.mono (fun _ _ ⟨x', d', rr⟩ => ⟨x', d', (hr _ _ _ _ _).1 rr⟩)
        (H.2.2.1 s hs x d kt)⟩) H

end EqBodyW

/-! ## Transitivity and the Euclidean law for raw trees -/

section Trans

variable {p₁ p₂ p₃ : K.P}
  {L₁ : ∀ q, K.le q p₁ → Type (max v u)} {D₁ : ∀ q (h : K.le q p₁), Sec.{v, u} L₁ q h → Prop}
  {M₁ : ∀ q (h : K.le q p₁) (x : Sec.{v, u} L₁ q h), D₁ q h x → ∀ s, K.le s q → Type (max v u)}
  {E₁ : ∀ q (h : K.le q p₁) (x : Sec.{v, u} L₁ q h) (d : D₁ q h x) s (k : K.le s q),
    Sec.{v, u} (M₁ q h x d) s k → Prop}
  {L₂ : ∀ q, K.le q p₂ → Type (max v u)} {D₂ : ∀ q (h : K.le q p₂), Sec.{v, u} L₂ q h → Prop}
  {M₂ : ∀ q (h : K.le q p₂) (x : Sec.{v, u} L₂ q h), D₂ q h x → ∀ s, K.le s q → Type (max v u)}
  {E₂ : ∀ q (h : K.le q p₂) (x : Sec.{v, u} L₂ q h) (d : D₂ q h x) s (k : K.le s q),
    Sec.{v, u} (M₂ q h x d) s k → Prop}
  {L₃ : ∀ q, K.le q p₃ → Type (max v u)} {D₃ : ∀ q (h : K.le q p₃), Sec.{v, u} L₃ q h → Prop}
  {M₃ : ∀ q (h : K.le q p₃) (x : Sec.{v, u} L₃ q h), D₃ q h x → ∀ s, K.le s q → Type (max v u)}
  {E₃ : ∀ q (h : K.le q p₃) (x : Sec.{v, u} L₃ q h) (d : D₃ q h x) s (k : K.le s q),
    Sec.{v, u} (M₃ q h x d) s k → Prop}

/-- The relation of raw trees is transitive at the stages below `q₀`, when at these stages the relation of shapes
composes (`hA`), the relation of positions is Euclidean at related shapes (`hB`), the relation of positions of the
first and the third signature is stable under restriction (`hM`), and every position of a shape of the first
signature is related, on a cover, to a position of a related shape of the second (`hT`). -/
theorem NR_trans {RA₁₂ : ShapeRel.{v, u} L₁ L₂} {RA₂₃ : ShapeRel.{v, u} L₂ L₃} {RA₁₃ : ShapeRel.{v, u} L₁ L₃}
    {RB₁₂ : PosRel.{v, u} M₁ M₂} {RB₂₃ : PosRel.{v, u} M₂ M₃} {RB₁₃ : PosRel.{v, u} M₁ M₃} (q₀ : K.P)
    (hA : ∀ t (k₁ : K.le t p₁) (k₂ : K.le t p₂) (k₃ : K.le t p₃) x y z, K.le t q₀ →
      RA₁₂ t k₁ k₂ x y → RA₂₃ t k₂ k₃ y z → RA₁₃ t k₁ k₃ x z)
    (hB : ∀ s₁ (hs₁ : K.le s₁ p₁) (x₁ : Sec.{v, u} L₁ s₁ hs₁) (d₁ : D₁ s₁ hs₁ x₁) s₂ (hs₂ : K.le s₂ p₂)
        (x₂ : Sec.{v, u} L₂ s₂ hs₂) (d₂ : D₂ s₂ hs₂ x₂) s₃ (hs₃ : K.le s₃ p₃) (x₃ : Sec.{v, u} L₃ s₃ hs₃)
        (d₃ : D₃ s₃ hs₃ x₃) t (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃) y₁ y₂ y₃, K.le t q₀ →
      RA₁₂ t (K.trans k₁ hs₁) (K.trans k₂ hs₂) (rs x₁ k₁) (rs x₂ k₂) →
      RA₂₃ t (K.trans k₂ hs₂) (K.trans k₃ hs₃) (rs x₂ k₂) (rs x₃ k₃) →
      RA₁₃ t (K.trans k₁ hs₁) (K.trans k₃ hs₃) (rs x₁ k₁) (rs x₃ k₃) →
      RB₁₂ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ y₁ y₂ → RB₁₃ s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ t k₁ k₃ y₁ y₃ →
      RB₂₃ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₂ k₃ y₂ y₃)
    (hM : ∀ s₁ (hs₁ : K.le s₁ p₁) (x₁ : Sec.{v, u} L₁ s₁ hs₁) (d₁ : D₁ s₁ hs₁ x₁) s₃ (hs₃ : K.le s₃ p₃)
        (x₃ : Sec.{v, u} L₃ s₃ hs₃) (d₃ : D₃ s₃ hs₃ x₃) t (k₁ : K.le t s₁) (k₃ : K.le t s₃) y₁ y₃, K.le t q₀ →
      RB₁₃ s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ t k₁ k₃ y₁ y₃ → ∀ w (kw : K.le w t),
      RB₁₃ s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ w (K.trans kw k₁) (K.trans kw k₃) (rs y₁ kw) (rs y₃ kw))
    (hT : ∀ s₁ (hs₁ : K.le s₁ p₁) (x₁ : Sec.{v, u} L₁ s₁ hs₁) (d₁ : D₁ s₁ hs₁ x₁) s₂ (hs₂ : K.le s₂ p₂)
        (x₂ : Sec.{v, u} L₂ s₂ hs₂) (d₂ : D₂ s₂ hs₂ x₂) t (k₁ : K.le t s₁) (k₂ : K.le t s₂), K.le t q₀ →
      RA₁₂ t (K.trans k₁ hs₁) (K.trans k₂ hs₂) (rs x₁ k₁) (rs x₂ k₂) →
      ∀ y₁ : Sec.{v, u} (M₁ s₁ hs₁ x₁ d₁) t k₁, E₁ s₁ hs₁ x₁ d₁ t k₁ y₁ → Loc t (fun w kw =>
        ∃ y₂ : Sec.{v, u} (M₂ s₂ hs₂ x₂ d₂) w (K.trans kw k₂), E₂ s₂ hs₂ x₂ d₂ w _ y₂ ∧
          RB₁₂ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ w (K.trans kw k₁) (K.trans kw k₂) (rs y₁ kw) y₂)) :
    ∀ {s₁ : K.P} {hs₁ : K.le s₁ p₁} (τ₁ : Tr L₁ D₁ M₁ E₁ s₁ hs₁) {s₂ : K.P} {hs₂ : K.le s₂ p₂}
      (τ₂ : Tr L₂ D₂ M₂ E₂ s₂ hs₂) {s₃ : K.P} {hs₃ : K.le s₃ p₃} (τ₃ : Tr L₃ D₃ M₃ E₃ s₃ hs₃) (t : K.P)
      (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃), K.le t q₀ →
      NR RA₁₂ RB₁₂ τ₁ τ₂ t k₁ k₂ → NR RA₂₃ RB₂₃ τ₂ τ₃ t k₂ k₃ → NR RA₁₃ RB₁₃ τ₁ τ₃ t k₁ k₃ := by
  intro s₁ hs₁ τ₁
  induction τ₁ with
  | sup x₁ d₁ f₁ ih₁ =>
    intro s₂ hs₂ τ₂
    induction τ₂ with
    | sup x₂ d₂ f₂ _ =>
      intro s₃ hs₃ τ₃
      induction τ₃ with
      | sup x₃ d₃ f₃ _ =>
        intro t k₁ k₂ k₃ hq H12 H23
        refine Loc.mono (fun u ku ⟨G1, G2⟩ => ?_) (Loc.and (Loc.her H12) (Loc.her H23))
        have A1 := G1 u (K.refl u)
        have A2 := G2 u (K.refl u)
        have hu : K.le u q₀ := K.trans ku hq
        refine ⟨hA u _ _ _ _ _ _ hu A1.1 A2.1, fun w kw => ⟨fun y₁ y₃ e₁ e₃ r => ?_, fun y₁ y₃ e₁ e₃ r => ?_⟩⟩
        · have hw : K.le w q₀ := K.trans kw hu
          refine NR_loc RA₁₃ RB₁₃ _ _ _ _ _ (Loc.mono (fun v kv ⟨y₂, e₂, r₁₂⟩ => ?_)
            (Loc.res (hT _ _ _ d₁ _ _ _ d₂ u (K.trans ku k₁) (K.trans ku k₂) hu A1.1 y₁ e₁) w kw))
          have hv : K.le v q₀ := K.trans kv hw
          have B1 := G1 v (K.trans kv kw)
          have B2 := G2 v (K.trans kv kw)
          have r₁₃ := hM _ _ _ d₁ _ _ _ d₃ w _ _ _ _ hw r v kv
          have r₂₃ := hB _ _ _ d₁ _ _ _ d₂ _ _ _ d₃ v _ _ _ _ _ _ hv B1.1 B2.1
            (hA v _ _ _ _ _ _ hv B1.1 B2.1) r₁₂ r₁₃
          have n₁₂ := (A1.2 v (K.trans kv kw)).1 y₁ y₂ e₁ e₂ r₁₂
          have n₂₃ := ((G2 w kw).2 v kv).2 y₂ y₃ e₂ e₃ r₂₃
          exact ih₁ u _ y₁ e₁ _ _ v _ _ _ hv n₁₂ n₂₃
        · have hw : K.le w q₀ := K.trans kw hu
          have W1 := G1 w kw
          refine NR_loc RA₁₃ RB₁₃ _ _ _ _ _ (Loc.mono (fun v kv ⟨y₂, e₂, r₁₂⟩ => ?_)
            (hT _ _ _ d₁ _ _ _ d₂ w (K.trans kw (K.trans ku k₁)) (K.trans kw (K.trans ku k₂)) hw W1.1 y₁ e₁))
          have hv : K.le v q₀ := K.trans kv hw
          have B1 := G1 v (K.trans kv kw)
          have B2 := G2 v (K.trans kv kw)
          have r₁₃ := hM _ _ _ d₁ _ _ _ d₃ w _ _ _ _ hw r v kv
          have r₂₃ := hB _ _ _ d₁ _ _ _ d₂ _ _ _ d₃ v _ _ _ _ _ _ hv B1.1 B2.1
            (hA v _ _ _ _ _ _ hv B1.1 B2.1) r₁₂ r₁₃
          have n₁₂ := (W1.2 v kv).1 y₁ y₂ e₁ e₂ r₁₂
          have n₂₃ := (A2.2 v (K.trans kv kw)).2 y₂ y₃ e₂ e₃ r₂₃
          exact ih₁ w _ y₁ e₁ _ _ v _ _ _ hv n₁₂ n₂₃
      | gn C₃ c₃ ih₃ =>
        intro t k₁ k₂ k₃ hq H12 H23
        exact Loc.mono (fun u ku G m₃ => ih₃ u _ m₃ u _ _ _ (K.trans ku hq)
          (NR_mono RA₁₂ RB₁₂ _ _ _ _ _ H12 u ku) (G m₃)) H23
    | gn C₂ c₂ ih₂ =>
      intro s₃ hs₃ τ₃
      cases τ₃ with
      | sup x₃ d₃ f₃ =>
        intro t k₁ k₂ k₃ hq H12 H23
        refine NR_loc RA₁₃ RB₁₃ _ _ _ _ _ (Loc.bind (Loc.and H12 H23) (fun u ku G => ?_))
        refine Loc.mono (fun w kw ⟨m₂⟩ => ?_) (Loc.cover C₂ (K.trans ku k₂))
        exact ih₂ w _ m₂ _ w _ _ _ (K.trans kw (K.trans ku hq)) ((G w kw).1 m₂) ((G w kw).2 m₂)
      | gn C₃ c₃ =>
        intro t k₁ k₂ k₃ hq H12 H23
        refine Loc.mono (fun u ku ⟨G1, G2⟩ m₃ => ?_) (Loc.and (Loc.her H12) (Loc.her H23))
        refine NR_loc RA₁₃ RB₁₃ (.sup x₁ d₁ f₁) (c₃ u _ m₃) _ _ _ (Loc.mono (fun w kw ⟨m₂⟩ => ?_)
          (Loc.cover C₂ (K.trans ku k₂)))
        exact ih₂ w _ m₂ _ w _ _ _ (K.trans kw (K.trans ku hq)) (G1 w kw m₂) ((G2 u (K.refl u) w kw).2 m₂ m₃)
  | gn C₁ c₁ ih₁ =>
    intro s₂ hs₂ τ₂
    cases τ₂ with
    | sup x₂ d₂ f₂ =>
      intro s₃ hs₃ τ₃
      cases τ₃ with
      | sup x₃ d₃ f₃ =>
        intro t k₁ k₂ k₃ hq H12 H23
        exact Loc.mono (fun u ku G m₁ => ih₁ u _ m₁ _ _ u _ _ _ (K.trans ku hq) (G m₁)
          (NR_mono RA₂₃ RB₂₃ _ _ _ _ _ H23 u ku)) H12
      | gn C₃ c₃ =>
        intro t k₁ k₂ k₃ hq H12 H23
        refine Loc.mono (fun u ku ⟨G1, G2⟩ w kw => ⟨fun m₁ m₃ => ?_, fun m₁ m₃ => ?_⟩)
          (Loc.and (Loc.her H12) (Loc.her H23))
        · exact ih₁ u _ m₁ _ _ w _ _ _ (K.trans kw (K.trans ku hq))
            (NR_mono RA₁₂ RB₁₂ _ _ _ _ _ (G1 u (K.refl u) m₁) w kw) (G2 w kw m₃)
        · exact ih₁ w _ m₁ _ _ w _ _ _ (K.trans kw (K.trans ku hq)) (G1 w kw m₁)
            (NR_mono RA₂₃ RB₂₃ (.sup x₂ d₂ f₂) (c₃ u _ m₃) _ _ _ (G2 u (K.refl u) m₃) w kw)
    | gn C₂ c₂ =>
      intro s₃ hs₃ τ₃
      cases τ₃ with
      | sup x₃ d₃ f₃ =>
        intro t k₁ k₂ k₃ hq H12 H23
        refine Loc.mono (fun u ku ⟨G1, G2⟩ m₁ => ?_) (Loc.and (Loc.her H12) (Loc.her H23))
        refine NR_loc RA₁₃ RB₁₃ _ _ _ _ _ (Loc.mono (fun w kw ⟨m₂⟩ => ?_) (Loc.cover C₂ (K.trans ku k₂)))
        exact ih₁ u _ m₁ _ _ w _ _ _ (K.trans kw (K.trans ku hq)) ((G1 u (K.refl u) w kw).1 m₁ m₂) (G2 w kw m₂)
      | gn C₃ c₃ =>
        intro t k₁ k₂ k₃ hq H12 H23
        refine Loc.mono (fun u ku ⟨G1, G2⟩ w kw => ⟨fun m₁ m₃ => ?_, fun m₁ m₃ => ?_⟩)
          (Loc.and (Loc.her H12) (Loc.her H23))
        · refine NR_loc RA₁₃ RB₁₃ _ _ _ _ _ (Loc.mono (fun v kv ⟨m₂⟩ => ?_)
            (Loc.cover C₂ (K.trans kw (K.trans ku k₂))))
          exact ih₁ u _ m₁ _ _ v _ _ _ (K.trans kv (K.trans kw (K.trans ku hq)))
            ((G1 u (K.refl u) v (K.trans kv kw)).1 m₁ m₂) ((G2 w kw v kv).2 m₂ m₃)
        · refine NR_loc RA₁₃ RB₁₃ _ _ _ _ _ (Loc.mono (fun v kv ⟨m₂⟩ => ?_)
            (Loc.cover C₂ (K.trans kw (K.trans ku k₂))))
          exact ih₁ w _ m₁ _ _ v _ _ _ (K.trans kv (K.trans kw (K.trans ku hq)))
            ((G1 w kw v kv).1 m₁ m₂) ((G2 u (K.refl u) v (K.trans kv kw)).2 m₂ m₃)

/-- The relation of raw trees is Euclidean at the stages below `q₀`, when at these stages the relation of shapes is
Euclidean (`hA`), the relation of positions composes at related shapes (`hB`), the relation of positions of the
second and the third signature is stable under restriction (`hM`), and every position of a shape of the second
signature is related, on a cover, to a position of a related shape of the first (`hT`). -/
theorem NR_euclid {RA₁₂ : ShapeRel.{v, u} L₁ L₂} {RA₂₃ : ShapeRel.{v, u} L₂ L₃} {RA₁₃ : ShapeRel.{v, u} L₁ L₃}
    {RB₁₂ : PosRel.{v, u} M₁ M₂} {RB₂₃ : PosRel.{v, u} M₂ M₃} {RB₁₃ : PosRel.{v, u} M₁ M₃} (q₀ : K.P)
    (hA : ∀ t (k₁ : K.le t p₁) (k₂ : K.le t p₂) (k₃ : K.le t p₃) x y z, K.le t q₀ →
      RA₁₂ t k₁ k₂ x y → RA₁₃ t k₁ k₃ x z → RA₂₃ t k₂ k₃ y z)
    (hB : ∀ s₁ (hs₁ : K.le s₁ p₁) (x₁ : Sec.{v, u} L₁ s₁ hs₁) (d₁ : D₁ s₁ hs₁ x₁) s₂ (hs₂ : K.le s₂ p₂)
        (x₂ : Sec.{v, u} L₂ s₂ hs₂) (d₂ : D₂ s₂ hs₂ x₂) s₃ (hs₃ : K.le s₃ p₃) (x₃ : Sec.{v, u} L₃ s₃ hs₃)
        (d₃ : D₃ s₃ hs₃ x₃) t (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃) y₁ y₂ y₃, K.le t q₀ →
      RA₁₂ t (K.trans k₁ hs₁) (K.trans k₂ hs₂) (rs x₁ k₁) (rs x₂ k₂) →
      RA₁₃ t (K.trans k₁ hs₁) (K.trans k₃ hs₃) (rs x₁ k₁) (rs x₃ k₃) →
      RA₂₃ t (K.trans k₂ hs₂) (K.trans k₃ hs₃) (rs x₂ k₂) (rs x₃ k₃) →
      RB₁₂ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ y₁ y₂ → RB₂₃ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₂ k₃ y₂ y₃ →
      RB₁₃ s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ t k₁ k₃ y₁ y₃)
    (hM : ∀ s₂ (hs₂ : K.le s₂ p₂) (x₂ : Sec.{v, u} L₂ s₂ hs₂) (d₂ : D₂ s₂ hs₂ x₂) s₃ (hs₃ : K.le s₃ p₃)
        (x₃ : Sec.{v, u} L₃ s₃ hs₃) (d₃ : D₃ s₃ hs₃ x₃) t (k₂ : K.le t s₂) (k₃ : K.le t s₃) y₂ y₃, K.le t q₀ →
      RB₂₃ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₂ k₃ y₂ y₃ → ∀ w (kw : K.le w t),
      RB₂₃ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ w (K.trans kw k₂) (K.trans kw k₃) (rs y₂ kw) (rs y₃ kw))
    (hT : ∀ s₁ (hs₁ : K.le s₁ p₁) (x₁ : Sec.{v, u} L₁ s₁ hs₁) (d₁ : D₁ s₁ hs₁ x₁) s₂ (hs₂ : K.le s₂ p₂)
        (x₂ : Sec.{v, u} L₂ s₂ hs₂) (d₂ : D₂ s₂ hs₂ x₂) t (k₁ : K.le t s₁) (k₂ : K.le t s₂), K.le t q₀ →
      RA₁₂ t (K.trans k₁ hs₁) (K.trans k₂ hs₂) (rs x₁ k₁) (rs x₂ k₂) →
      ∀ y₂ : Sec.{v, u} (M₂ s₂ hs₂ x₂ d₂) t k₂, E₂ s₂ hs₂ x₂ d₂ t k₂ y₂ → Loc t (fun w kw =>
        ∃ y₁ : Sec.{v, u} (M₁ s₁ hs₁ x₁ d₁) w (K.trans kw k₁), E₁ s₁ hs₁ x₁ d₁ w _ y₁ ∧
          RB₁₂ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ w (K.trans kw k₁) (K.trans kw k₂) y₁ (rs y₂ kw)))
    {s₁ : K.P} {hs₁ : K.le s₁ p₁} (τ₁ : Tr L₁ D₁ M₁ E₁ s₁ hs₁) {s₂ : K.P} {hs₂ : K.le s₂ p₂}
    (τ₂ : Tr L₂ D₂ M₂ E₂ s₂ hs₂) {s₃ : K.P} {hs₃ : K.le s₃ p₃} (τ₃ : Tr L₃ D₃ M₃ E₃ s₃ hs₃) (t : K.P)
    (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃) (hq : K.le t q₀)
    (H12 : NR RA₁₂ RB₁₂ τ₁ τ₂ t k₁ k₂) (H13 : NR RA₁₃ RB₁₃ τ₁ τ₃ t k₁ k₃) : NR RA₂₃ RB₂₃ τ₂ τ₃ t k₂ k₃ :=
  NR_trans (RA₁₂ := RA₁₂.conv) (RA₂₃ := RA₁₃) (RA₁₃ := RA₂₃) (RB₁₂ := RB₁₂.conv) (RB₂₃ := RB₁₃) (RB₁₃ := RB₂₃) q₀
    (fun t k₂ k₁ k₃ y x z hq a b => hA t k₁ k₂ k₃ x y z hq a b)
    (fun s₂ hs₂ x₂ d₂ s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ t k₂ k₁ k₃ y₂ y₁ y₃ hq a12 a13 a23 b12 b23 =>
      hB s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₁ k₂ k₃ y₁ y₂ y₃ hq a12 a13 a23 b12 b23)
    hM
    (fun s₂ hs₂ x₂ d₂ s₁ hs₁ x₁ d₁ t k₂ k₁ hq a y₂ e₂ => hT s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ hq a y₂ e₂)
    τ₂ τ₁ τ₃ t k₂ k₁ k₃ hq (NR_conv RA₁₂ RB₁₂ τ₁ τ₂ t k₁ k₂ H12) H13

/-- The relation of raw sections of trees is transitive at the stages below `q₀`, under the hypotheses of
`NR_trans`. -/
theorem SR_trans {RA₁₂ : ShapeRel.{v, u} L₁ L₂} {RA₂₃ : ShapeRel.{v, u} L₂ L₃} {RA₁₃ : ShapeRel.{v, u} L₁ L₃}
    {RB₁₂ : PosRel.{v, u} M₁ M₂} {RB₂₃ : PosRel.{v, u} M₂ M₃} {RB₁₃ : PosRel.{v, u} M₁ M₃} (q₀ : K.P)
    (hA : ∀ t (k₁ : K.le t p₁) (k₂ : K.le t p₂) (k₃ : K.le t p₃) x y z, K.le t q₀ →
      RA₁₂ t k₁ k₂ x y → RA₂₃ t k₂ k₃ y z → RA₁₃ t k₁ k₃ x z)
    (hB : ∀ s₁ (hs₁ : K.le s₁ p₁) (x₁ : Sec.{v, u} L₁ s₁ hs₁) (d₁ : D₁ s₁ hs₁ x₁) s₂ (hs₂ : K.le s₂ p₂)
        (x₂ : Sec.{v, u} L₂ s₂ hs₂) (d₂ : D₂ s₂ hs₂ x₂) s₃ (hs₃ : K.le s₃ p₃) (x₃ : Sec.{v, u} L₃ s₃ hs₃)
        (d₃ : D₃ s₃ hs₃ x₃) t (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃) y₁ y₂ y₃, K.le t q₀ →
      RA₁₂ t (K.trans k₁ hs₁) (K.trans k₂ hs₂) (rs x₁ k₁) (rs x₂ k₂) →
      RA₂₃ t (K.trans k₂ hs₂) (K.trans k₃ hs₃) (rs x₂ k₂) (rs x₃ k₃) →
      RA₁₃ t (K.trans k₁ hs₁) (K.trans k₃ hs₃) (rs x₁ k₁) (rs x₃ k₃) →
      RB₁₂ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ y₁ y₂ → RB₁₃ s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ t k₁ k₃ y₁ y₃ →
      RB₂₃ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₂ k₃ y₂ y₃)
    (hM : ∀ s₁ (hs₁ : K.le s₁ p₁) (x₁ : Sec.{v, u} L₁ s₁ hs₁) (d₁ : D₁ s₁ hs₁ x₁) s₃ (hs₃ : K.le s₃ p₃)
        (x₃ : Sec.{v, u} L₃ s₃ hs₃) (d₃ : D₃ s₃ hs₃ x₃) t (k₁ : K.le t s₁) (k₃ : K.le t s₃) y₁ y₃, K.le t q₀ →
      RB₁₃ s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ t k₁ k₃ y₁ y₃ → ∀ w (kw : K.le w t),
      RB₁₃ s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ w (K.trans kw k₁) (K.trans kw k₃) (rs y₁ kw) (rs y₃ kw))
    (hT : ∀ s₁ (hs₁ : K.le s₁ p₁) (x₁ : Sec.{v, u} L₁ s₁ hs₁) (d₁ : D₁ s₁ hs₁ x₁) s₂ (hs₂ : K.le s₂ p₂)
        (x₂ : Sec.{v, u} L₂ s₂ hs₂) (d₂ : D₂ s₂ hs₂ x₂) t (k₁ : K.le t s₁) (k₂ : K.le t s₂), K.le t q₀ →
      RA₁₂ t (K.trans k₁ hs₁) (K.trans k₂ hs₂) (rs x₁ k₁) (rs x₂ k₂) →
      ∀ y₁ : Sec.{v, u} (M₁ s₁ hs₁ x₁ d₁) t k₁, E₁ s₁ hs₁ x₁ d₁ t k₁ y₁ → Loc t (fun w kw =>
        ∃ y₂ : Sec.{v, u} (M₂ s₂ hs₂ x₂ d₂) w (K.trans kw k₂), E₂ s₂ hs₂ x₂ d₂ w _ y₂ ∧
          RB₁₂ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ w (K.trans kw k₁) (K.trans kw k₂) (rs y₁ kw) y₂))
    {q : K.P} {h₁ : K.le q p₁} {h₂ : K.le q p₂} {h₃ : K.le q p₃} {z₁ : Sec.{v, u} (Tr L₁ D₁ M₁ E₁) q h₁}
    {z₂ : Sec.{v, u} (Tr L₂ D₂ M₂ E₂) q h₂} {z₃ : Sec.{v, u} (Tr L₃ D₃ M₃ E₃) q h₃} (hq : K.le q q₀)
    (H12 : SR RA₁₂ RB₁₂ q h₁ h₂ z₁ z₂) (H23 : SR RA₂₃ RB₂₃ q h₂ h₃ z₂ z₃) : SR RA₁₃ RB₁₃ q h₁ h₃ z₁ z₃ :=
  Loc.mono (fun s k ⟨G1, G2⟩ t kt =>
    ⟨NR_trans q₀ hA hB hM hT _ _ _ t _ _ _ (K.trans kt (K.trans k hq)) (G1 s (K.refl s) t kt).1
        (G2 t kt t (K.refl t)).1,
      NR_trans q₀ hA hB hM hT _ _ _ t _ _ _ (K.trans kt (K.trans k hq)) (G1 t kt t (K.refl t)).1
        (G2 s (K.refl s) t kt).2⟩) (Loc.and (Loc.her H12) (Loc.her H23))

/-- The relation of raw sections of trees is Euclidean at the stages below `q₀`, under the hypotheses of
`NR_euclid`. -/
theorem SR_euclid {RA₁₂ : ShapeRel.{v, u} L₁ L₂} {RA₂₃ : ShapeRel.{v, u} L₂ L₃} {RA₁₃ : ShapeRel.{v, u} L₁ L₃}
    {RB₁₂ : PosRel.{v, u} M₁ M₂} {RB₂₃ : PosRel.{v, u} M₂ M₃} {RB₁₃ : PosRel.{v, u} M₁ M₃} (q₀ : K.P)
    (hA : ∀ t (k₁ : K.le t p₁) (k₂ : K.le t p₂) (k₃ : K.le t p₃) x y z, K.le t q₀ →
      RA₁₂ t k₁ k₂ x y → RA₁₃ t k₁ k₃ x z → RA₂₃ t k₂ k₃ y z)
    (hB : ∀ s₁ (hs₁ : K.le s₁ p₁) (x₁ : Sec.{v, u} L₁ s₁ hs₁) (d₁ : D₁ s₁ hs₁ x₁) s₂ (hs₂ : K.le s₂ p₂)
        (x₂ : Sec.{v, u} L₂ s₂ hs₂) (d₂ : D₂ s₂ hs₂ x₂) s₃ (hs₃ : K.le s₃ p₃) (x₃ : Sec.{v, u} L₃ s₃ hs₃)
        (d₃ : D₃ s₃ hs₃ x₃) t (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃) y₁ y₂ y₃, K.le t q₀ →
      RA₁₂ t (K.trans k₁ hs₁) (K.trans k₂ hs₂) (rs x₁ k₁) (rs x₂ k₂) →
      RA₁₃ t (K.trans k₁ hs₁) (K.trans k₃ hs₃) (rs x₁ k₁) (rs x₃ k₃) →
      RA₂₃ t (K.trans k₂ hs₂) (K.trans k₃ hs₃) (rs x₂ k₂) (rs x₃ k₃) →
      RB₁₂ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ y₁ y₂ → RB₂₃ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₂ k₃ y₂ y₃ →
      RB₁₃ s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ t k₁ k₃ y₁ y₃)
    (hM : ∀ s₂ (hs₂ : K.le s₂ p₂) (x₂ : Sec.{v, u} L₂ s₂ hs₂) (d₂ : D₂ s₂ hs₂ x₂) s₃ (hs₃ : K.le s₃ p₃)
        (x₃ : Sec.{v, u} L₃ s₃ hs₃) (d₃ : D₃ s₃ hs₃ x₃) t (k₂ : K.le t s₂) (k₃ : K.le t s₃) y₂ y₃, K.le t q₀ →
      RB₂₃ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₂ k₃ y₂ y₃ → ∀ w (kw : K.le w t),
      RB₂₃ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ w (K.trans kw k₂) (K.trans kw k₃) (rs y₂ kw) (rs y₃ kw))
    (hT : ∀ s₁ (hs₁ : K.le s₁ p₁) (x₁ : Sec.{v, u} L₁ s₁ hs₁) (d₁ : D₁ s₁ hs₁ x₁) s₂ (hs₂ : K.le s₂ p₂)
        (x₂ : Sec.{v, u} L₂ s₂ hs₂) (d₂ : D₂ s₂ hs₂ x₂) t (k₁ : K.le t s₁) (k₂ : K.le t s₂), K.le t q₀ →
      RA₁₂ t (K.trans k₁ hs₁) (K.trans k₂ hs₂) (rs x₁ k₁) (rs x₂ k₂) →
      ∀ y₂ : Sec.{v, u} (M₂ s₂ hs₂ x₂ d₂) t k₂, E₂ s₂ hs₂ x₂ d₂ t k₂ y₂ → Loc t (fun w kw =>
        ∃ y₁ : Sec.{v, u} (M₁ s₁ hs₁ x₁ d₁) w (K.trans kw k₁), E₁ s₁ hs₁ x₁ d₁ w _ y₁ ∧
          RB₁₂ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ w (K.trans kw k₁) (K.trans kw k₂) y₁ (rs y₂ kw)))
    {q : K.P} {h₁ : K.le q p₁} {h₂ : K.le q p₂} {h₃ : K.le q p₃} {z₁ : Sec.{v, u} (Tr L₁ D₁ M₁ E₁) q h₁}
    {z₂ : Sec.{v, u} (Tr L₂ D₂ M₂ E₂) q h₂} {z₃ : Sec.{v, u} (Tr L₃ D₃ M₃ E₃) q h₃} (hq : K.le q q₀)
    (H12 : SR RA₁₂ RB₁₂ q h₁ h₂ z₁ z₂) (H13 : SR RA₁₃ RB₁₃ q h₁ h₃ z₁ z₃) : SR RA₂₃ RB₂₃ q h₂ h₃ z₂ z₃ :=
  Loc.mono (fun s k ⟨G1, G3⟩ t kt =>
    ⟨NR_euclid q₀ hA hB hM hT _ _ _ t _ _ _ (K.trans kt (K.trans k hq)) (G1 s (K.refl s) t kt).2
        (G3 t kt t (K.refl t)).1,
      NR_euclid q₀ hA hB hM hT _ _ _ t _ _ _ (K.trans kt (K.trans k hq)) (G1 t kt t (K.refl t)).1
        (G3 s (K.refl s) t kt).2⟩) (Loc.and (Loc.her H12) (Loc.her H13))

/-- The body of the equality of codes of W-types is transitive, when its components are: the equalities compose
(`he`, `hebT`), the relations compose (`hrT`, `hrbT`), the relation of shapes is Euclidean (`hrE`), the relations and
the equalities of the codes of positions are stable under restriction, and the equality of the codes of positions has
local character (`hebL`). -/
theorem EqBodyW.trans {r₁₂ : ShapeRel.{v, u} L₁ L₂} {r₂₃ : ShapeRel.{v, u} L₂ L₃} {r₁₃ : ShapeRel.{v, u} L₁ L₃}
    {e₁₂ : (q : K.P) → K.le q p₁ → K.le q p₂ → Prop} {e₂₃ : (q : K.P) → K.le q p₂ → K.le q p₃ → Prop}
    {e₁₃ : (q : K.P) → K.le q p₁ → K.le q p₃ → Prop}
    {eb₁₂ : (s : K.P) → (hs : K.le s p₁) → (x : Sec.{v, u} L₁ s hs) → D₁ s hs x → (s' : K.P) →
      (hs' : K.le s' p₂) → (x' : Sec.{v, u} L₂ s' hs') → D₂ s' hs' x' → (t : K.P) → K.le t s → K.le t s' → Prop}
    {eb₂₃ : (s : K.P) → (hs : K.le s p₂) → (x : Sec.{v, u} L₂ s hs) → D₂ s hs x → (s' : K.P) →
      (hs' : K.le s' p₃) → (x' : Sec.{v, u} L₃ s' hs') → D₃ s' hs' x' → (t : K.P) → K.le t s → K.le t s' → Prop}
    {eb₁₃ : (s : K.P) → (hs : K.le s p₁) → (x : Sec.{v, u} L₁ s hs) → D₁ s hs x → (s' : K.P) →
      (hs' : K.le s' p₃) → (x' : Sec.{v, u} L₃ s' hs') → D₃ s' hs' x' → (t : K.P) → K.le t s → K.le t s' → Prop}
    {rb₁₂ : PosRel.{v, u} M₁ M₂} {rb₂₃ : PosRel.{v, u} M₂ M₃} {rb₁₃ : PosRel.{v, u} M₁ M₃} {q : K.P}
    {h₁ : K.le q p₁} {h₂ : K.le q p₂} {h₃ : K.le q p₃}
    (he : ∀ t k₁ k₂ k₃, K.le t q → e₁₂ t k₁ k₂ → e₂₃ t k₂ k₃ → e₁₃ t k₁ k₃)
    (hrT : ∀ t k₁ k₂ k₃ x y z, K.le t q → r₁₂ t k₁ k₂ x y → r₂₃ t k₂ k₃ y z → r₁₃ t k₁ k₃ x z)
    (hrE : ∀ t k₁ k₂ k₃ x y z, K.le t q → r₁₂ t k₁ k₂ x y → r₁₃ t k₁ k₃ x z → r₂₃ t k₂ k₃ y z)
    (hrM₁₂ : ∀ t k₁ k₂ x y, r₁₂ t k₁ k₂ x y → ∀ w (kw : K.le w t),
      r₁₂ w (K.trans kw k₁) (K.trans kw k₂) (rs x kw) (rs y kw))
    (hrM₂₃ : ∀ t k₂ k₃ y z, r₂₃ t k₂ k₃ y z → ∀ w (kw : K.le w t),
      r₂₃ w (K.trans kw k₂) (K.trans kw k₃) (rs y kw) (rs z kw))
    (hrM₁₃ : ∀ t k₁ k₃ x z, r₁₃ t k₁ k₃ x z → ∀ w (kw : K.le w t),
      r₁₃ w (K.trans kw k₁) (K.trans kw k₃) (rs x kw) (rs z kw))
    (hebT : ∀ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₁ k₂ k₃, K.le t q →
      eb₁₂ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ → eb₂₃ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₂ k₃ →
      eb₁₃ s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ t k₁ k₃)
    (hebM₁₂ : ∀ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂, eb₁₂ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ →
      ∀ w (kw : K.le w t), eb₁₂ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ w (K.trans kw k₁) (K.trans kw k₂))
    (hebM₂₃ : ∀ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₂ k₃, eb₂₃ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₂ k₃ →
      ∀ w (kw : K.le w t), eb₂₃ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ w (K.trans kw k₂) (K.trans kw k₃))
    (hebL : ∀ s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ t (k₁ : K.le t s₁) (k₃ : K.le t s₃),
      Loc t (fun w kw => eb₁₃ s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ w (K.trans kw k₁) (K.trans kw k₃)) →
      eb₁₃ s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ t k₁ k₃)
    (hrbT : ∀ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₁ k₂ k₃ y₁ y₂ y₃, K.le t q →
      eb₁₂ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ → eb₂₃ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₂ k₃ →
      rb₁₂ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ y₁ y₂ → rb₂₃ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₂ k₃ y₂ y₃ →
      rb₁₃ s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ t k₁ k₃ y₁ y₃)
    (hrbM₁₂ : ∀ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ y₁ y₂, rb₁₂ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ y₁ y₂ →
      ∀ w (kw : K.le w t),
      rb₁₂ s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ w (K.trans kw k₁) (K.trans kw k₂) (rs y₁ kw) (rs y₂ kw))
    (hrbM₂₃ : ∀ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₂ k₃ y₂ y₃, rb₂₃ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₂ k₃ y₂ y₃ →
      ∀ w (kw : K.le w t),
      rb₂₃ s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ w (K.trans kw k₂) (K.trans kw k₃) (rs y₂ kw) (rs y₃ kw))
    (H1 : EqBodyW D₁ D₂ E₁ E₂ r₁₂ e₁₂ eb₁₂ rb₁₂ q h₁ h₂) (H2 : EqBodyW D₂ D₃ E₂ E₃ r₂₃ e₂₃ eb₂₃ rb₂₃ q h₂ h₃) :
    EqBodyW D₁ D₃ E₁ E₃ r₁₃ e₁₃ eb₁₃ rb₁₃ q h₁ h₃ := by
  refine Loc.mono (fun t k ⟨G1, G2⟩ => ?_) (Loc.and (Loc.her H1) (Loc.her H2))
  have A1 := G1 t (K.refl t)
  have A2 := G2 t (K.refl t)
  refine ⟨he t _ _ _ k A1.1 A2.1, fun s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ kt₁ kt₃ rr => ?_, fun s₁ hs₁ x₁ d₁ kt₁ => ?_,
    fun s₃ hs₃ x₃ d₃ kt₃ => ?_⟩
  · have Tot := A1.2.2.1 s₁ hs₁ x₁ d₁ kt₁
    have F : ∀ w (kw : K.le w t) (x₂ : Sec.{v, u} L₂ w (K.trans kw (K.trans k h₂))) (d₂ : D₂ w _ x₂),
        r₁₂ w (K.trans kw (K.trans k h₁)) (K.trans kw (K.trans k h₂)) (rs x₁ (K.trans kw kt₁)) x₂ →
        r₂₃ w (K.trans kw (K.trans k h₂)) (K.trans kw (K.trans k h₃)) x₂ (rs x₃ (K.trans kw kt₃)) ∧
        eb₁₂ s₁ hs₁ x₁ d₁ w _ x₂ d₂ w (K.trans kw kt₁) (K.refl w) ∧
        eb₂₃ w _ x₂ d₂ s₃ hs₃ x₃ d₃ w (K.refl w) (K.trans kw kt₃) := by
      intro w kw x₂ d₂ r12
      have r23 := hrE w _ _ _ _ _ _ (K.trans kw k) r12 (hrM₁₃ t _ _ _ _ rr w kw)
      exact ⟨r23, ((G1 w kw).2.1 s₁ hs₁ x₁ d₁ w _ x₂ d₂ (K.trans kw kt₁) (K.refl w) r12).1,
        ((G2 w kw).2.1 w _ x₂ d₂ s₃ hs₃ x₃ d₃ (K.refl w) (K.trans kw kt₃) r23).1⟩
    refine ⟨?_, fun u ku ktu y₁ e₁ => ?_, fun u ku ktu y₃ e₃ => ?_⟩
    · exact hebL _ _ _ _ _ _ _ _ t _ _ (Loc.mono (fun w kw ⟨x₂, d₂, r12⟩ =>
        hebT _ _ _ _ _ _ _ _ _ _ _ _ w _ _ _ (K.trans kw k) (F w kw x₂ d₂ r12).2.1 (F w kw x₂ d₂ r12).2.2) Tot)
    · refine Loc.bind Tot (fun w kw Gw => ?_)
      obtain ⟨x₂, d₂, r12⟩ := Gw w (K.refl w)
      have f := F w kw x₂ d₂ r12
      have T12 := ((G1 w kw).2.1 s₁ hs₁ x₁ d₁ w _ x₂ d₂ (K.trans kw kt₁) (K.refl w) r12).2.1 u ku
        (K.trans kw ktu) y₁ e₁
      refine Loc.bind T12 (fun w' kw' Gw' => ?_)
      obtain ⟨y₂, e₂, b12⟩ := Gw' w' (K.refl w')
      have r23' := hrM₂₃ w _ _ _ _ f.1 w' kw'
      have T23 := ((G2 w' (K.trans kw' kw)).2.1 w _ x₂ d₂ s₃ hs₃ x₃ d₃ kw' (K.trans kw' (K.trans kw kt₃))
        r23').2.1 w' kw' (K.refl w') y₂ e₂
      exact Loc.mono (fun w'' k'' ⟨y₃, e₃, b23⟩ => ⟨y₃, e₃,
        hrbT _ _ _ _ _ _ _ _ _ _ _ _ w'' _ _ _ _ _ _ (K.trans k'' (K.trans kw' (K.trans kw k)))
          (hebM₁₂ _ _ _ _ _ _ _ _ w _ _ f.2.1 w'' (K.trans k'' kw'))
          (hebM₂₃ _ _ _ _ _ _ _ _ w _ _ f.2.2 w'' (K.trans k'' kw'))
          (hrbM₁₂ _ _ _ _ _ _ _ _ w' _ _ _ _ b12 w'' k'') b23⟩) T23
    · refine Loc.bind Tot (fun w kw Gw => ?_)
      obtain ⟨x₂, d₂, r12⟩ := Gw w (K.refl w)
      have f := F w kw x₂ d₂ r12
      have T32 := ((G2 w kw).2.1 w _ x₂ d₂ s₃ hs₃ x₃ d₃ (K.refl w) (K.trans kw kt₃) f.1).2.2 u ku
        (K.trans kw ktu) y₃ e₃
      refine Loc.bind T32 (fun w' kw' Gw' => ?_)
      obtain ⟨y₂, e₂, b23⟩ := Gw' w' (K.refl w')
      have r12' := hrM₁₂ w _ _ _ _ r12 w' kw'
      have T21 := ((G1 w' (K.trans kw' kw)).2.1 s₁ hs₁ x₁ d₁ w _ x₂ d₂ (K.trans kw' (K.trans kw kt₁)) kw'
        r12').2.2 w' kw' (K.refl w') y₂ e₂
      exact Loc.mono (fun w'' k'' ⟨y₁, e₁, b12⟩ => ⟨y₁, e₁,
        hrbT _ _ _ _ _ _ _ _ _ _ _ _ w'' _ _ _ _ _ _ (K.trans k'' (K.trans kw' (K.trans kw k)))
          (hebM₁₂ _ _ _ _ _ _ _ _ w _ _ f.2.1 w'' (K.trans k'' kw'))
          (hebM₂₃ _ _ _ _ _ _ _ _ w _ _ f.2.2 w'' (K.trans k'' kw'))
          b12 (hrbM₂₃ _ _ _ _ _ _ _ _ w' _ _ _ _ b23 w'' k'')⟩) T21
  · refine Loc.bind (A1.2.2.1 s₁ hs₁ x₁ d₁ kt₁) (fun w kw Gw => ?_)
    obtain ⟨x₂, d₂, r12⟩ := Gw w (K.refl w)
    exact Loc.mono (fun w' kw' ⟨x₃, d₃, r23⟩ => ⟨x₃, d₃,
      hrT w' _ _ _ _ _ _ (K.trans kw' (K.trans kw k)) (hrM₁₂ w _ _ _ _ r12 w' kw') r23⟩)
      ((G2 w kw).2.2.1 w _ x₂ d₂ (K.refl w))
  · refine Loc.bind (A2.2.2.2 s₃ hs₃ x₃ d₃ kt₃) (fun w kw Gw => ?_)
    obtain ⟨x₂, d₂, r23⟩ := Gw w (K.refl w)
    exact Loc.mono (fun w' kw' ⟨x₁, d₁, r12⟩ => ⟨x₁, d₁,
      hrT w' _ _ _ _ _ _ (K.trans kw' (K.trans kw k)) r12 (hrM₂₃ w _ _ _ _ r23 w' kw')⟩)
      ((G1 w kw).2.2.2 w _ x₂ d₂ (K.refl w))

end Trans

/-! ## A test: shapes without positions -/

section Empty

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u} (M q h x d) s k → Prop}
  {L' : ∀ q, K.le q p' → Type (max v u)} {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
  {M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)}
  {E' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x) s (k : K.le s q),
    Sec.{v, u} (M' q h x d) s k → Prop}

/-- Two nodes whose shapes have no positions are related when their shapes are related on a cover. -/
theorem NR_sup_sup_of_empty (RA : ShapeRel.{v, u} L L') (RB : PosRel.{v, u} M M')
    (hE : ∀ s hs x d u k y, ¬ E s hs x d u k y) {s s' : K.P} {hs : K.le s p} {hs' : K.le s' p'}
    (x : Sec.{v, u} L s hs) (d : D s hs x)
    (f : ∀ u (k : K.le u s) (y : Sec.{v, u} (M s hs x d) u k), E s hs x d u k y → Tr L D M E u (K.trans k hs))
    (x' : Sec.{v, u} L' s' hs') (d' : D' s' hs' x')
    (f' : ∀ u (k : K.le u s') (y : Sec.{v, u} (M' s' hs' x' d') u k), E' s' hs' x' d' u k y →
      Tr L' D' M' E' u (K.trans k hs'))
    (t : K.P) (kt : K.le t s) (kt' : K.le t s') :
    NR RA RB (.sup x d f) (.sup x' d' f') t kt kt' ↔ Loc t (fun u ku =>
      RA u (K.trans (K.trans ku kt) hs) (K.trans (K.trans ku kt') hs') (rs x (K.trans ku kt))
        (rs x' (K.trans ku kt'))) :=
  ⟨Loc.mono fun _ _ G => G.1, Loc.mono fun _ _ G => ⟨G, fun _ _ =>
    ⟨fun y _ e _ _ => (hE _ _ _ _ _ _ y e).elim, fun y _ e _ _ => (hE _ _ _ _ _ _ y e).elim⟩⟩⟩

/-- With one shape and no positions, the gluing over a cover of nodes is related to a node. -/
example (q : K.P) (C : Cover K q) :
    NR (L := fun (s : K.P) (_ : K.le s q) => PUnit.{max v u + 1}) (D := fun _ _ _ => True)
      (M := fun _ _ _ _ _ _ => PUnit.{max v u + 1}) (E := fun _ _ _ _ _ _ _ => False)
      (L' := fun (s : K.P) (_ : K.le s q) => PUnit.{max v u + 1}) (D' := fun _ _ _ => True)
      (M' := fun _ _ _ _ _ _ => PUnit.{max v u + 1}) (E' := fun _ _ _ _ _ _ _ => False)
      (fun _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (.gn (h := K.refl q) C (fun _ _ _ => .sup (fun _ _ => ⟨⟩) trivial (fun _ _ _ e => e.elim)))
      (.sup (h := K.refl q) (fun _ _ => ⟨⟩) trivial (fun _ _ _ e => e.elim)) q (K.refl q) (K.refl q) :=
  Loc.unit fun _ _ _ => (NR_sup_sup_of_empty _ _ (fun _ _ _ _ _ _ _ e => e) _ _ _ _ _ _ _ _ _).2
    (Loc.unit fun _ _ => trivial)

end Empty

/-! ## Elements and amalgamation -/

section Imp

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u} (M q h x d) s k → Prop}
  {L' : ∀ q, K.le q p' → Type (max v u)} {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
  {M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)}
  {E' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x) s (k : K.le s q),
    Sec.{v, u} (M' q h x d) s k → Prop}

/-- The relation of trees is monotone in the relation of shapes and antitone in the relation of positions. -/
theorem NR_imp {RA RA' : ShapeRel.{v, u} L L'} {RB RB' : PosRel.{v, u} M M'}
    (hA : ∀ t k k' x x', RA t k k' x x' → RA' t k k' x x')
    (hB : ∀ s hs x d s' hs' x' d' t k k' y y', RB' s hs x d s' hs' x' d' t k k' y y' →
      RB s hs x d s' hs' x' d' t k k' y y') :
    ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) {s' : K.P} {hs' : K.le s' p'} (τ' : Tr L' D' M' E' s' hs')
      (t : K.P) (kt : K.le t s) (kt' : K.le t s'), NR RA RB τ τ' t kt kt' → NR RA' RB' τ τ' t kt kt' := by
  intro s hs τ
  induction τ with
  | sup x d f ih =>
    intro s' hs' τ'
    induction τ' with
    | sup x' d' f' _ =>
      exact fun t kt kt' H => Loc.mono (fun u ku G => ⟨hA _ _ _ _ _ G.1, fun w kw =>
        ⟨fun y y' e e' r => ih _ _ _ _ _ _ _ _ ((G.2 w kw).1 y y' e e' (hB _ _ _ _ _ _ _ _ _ _ _ _ _ r)),
          fun y y' e e' r => ih _ _ _ _ _ _ _ _ ((G.2 w kw).2 y y' e e' (hB _ _ _ _ _ _ _ _ _ _ _ _ _ r))⟩⟩) H
    | gn C' c' ih' =>
      exact fun t kt kt' H => Loc.mono (fun u ku G m' => ih' u _ m' u _ _ (G m')) H
  | gn C c ih =>
    intro s' hs' τ'
    cases τ' with
    | sup x' d' f' => exact fun t kt kt' H => Loc.mono (fun u ku G m => ih u _ m (.sup x' d' f') u _ _ (G m)) H
    | gn C' c' =>
      exact fun t kt kt' H => Loc.mono (fun u ku G w kw =>
        ⟨fun m m' => ih _ _ m _ _ _ _ ((G w kw).1 m m'), fun m m' => ih _ _ m _ _ _ _ ((G w kw).2 m m')⟩) H

end Imp

section El

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u} (M q h x d) s k → Prop}
  (RA : ShapeRel.{v, u} L L) (RB : PosRel.{v, u} M M)

/-- The relation of the trees of one signature is symmetric when the relations of shapes and of positions are. -/
theorem NR_symm_self (hA : ∀ t k k' x x', RA t k k' x x' → RA t k' k x' x)
    (hB : ∀ s hs x d s' hs' x' d' t k k' y y', RB s hs x d s' hs' x' d' t k k' y y' →
      RB s' hs' x' d' s hs x d t k' k y' y)
    {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) {s' : K.P} {hs' : K.le s' p} (τ' : Tr L D M E s' hs')
    (t : K.P) (kt : K.le t s) (kt' : K.le t s') (H : NR RA RB τ τ' t kt kt') : NR RA RB τ' τ t kt' kt :=
  NR_imp (RA := RA.conv) (RB := RB.conv) (fun _ _ _ _ _ a => hA _ _ _ _ _ a)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ b => hB _ _ _ _ _ _ _ _ _ _ _ _ _ b) τ' τ t kt' kt
    (NR_conv RA RB τ τ' t kt kt' H)

/-- The elements among the trees, hereditarily: the subtrees of a node are elements and are related at related
positions; the members of a gluing are elements and are compatible. -/
def elN : {s : K.P} → {hs : K.le s p} → Tr L D M E s hs → Prop
  | s, hs, .sup x d f => (∀ u (k : K.le u s) y e, elN (f u k y e)) ∧
      ∀ u (ku : K.le u s) w (kw : K.le w u) (y : Sec.{v, u} (M s hs x d) u ku)
        (y' : Sec.{v, u} (M s hs x d) w (K.trans kw ku)) (e : E s hs x d u ku y) (e' : E s hs x d w _ y'),
        RB s hs x d s hs x d w (K.trans kw ku) (K.trans kw ku) (rs y kw) y' →
        NR RA RB (f u ku y e) (f w _ y' e') w kw (K.refl w)
  | s, _, .gn C c => (∀ u (k : K.le u s) m, elN (c u k m)) ∧
      ∀ u (ku : K.le u s) w (kw : K.le w u) (m : C.C u ku) (m' : C.C w (K.trans kw ku)),
        NR RA RB (c u ku m) (c w _ m') w kw (K.refl w)

/-- The elements among the raw sections of trees: the tree at every stage is an element and is related to the trees
at the later stages. -/
def elS (q : K.P) (h : K.le q p) (z : Sec.{v, u} (Tr L D M E) q h) : Prop :=
  ∀ s (k : K.le s q), elN RA RB (z s k) ∧
    ∀ t (kt : K.le t s), NR RA RB (z s k) (z t (K.trans kt k)) t kt (K.refl t)

/-- The elements are stable under restriction. -/
theorem elS_mono {q : K.P} {h : K.le q p} {z : Sec.{v, u} (Tr L D M E) q h} (H : elS RA RB q h z) (s : K.P)
    (k : K.le s q) : elS RA RB s (K.trans k h) (rs z k) :=
  fun t kt => H t (K.trans kt k)

/-- An element is related to itself, when the relations of shapes and of positions are symmetric. -/
theorem elS_SR (hA : ∀ t k k' x x', RA t k k' x x' → RA t k' k x' x)
    (hB : ∀ s hs x d s' hs' x' d' t k k' y y', RB s hs x d s' hs' x' d' t k k' y y' →
      RB s' hs' x' d' s hs x d t k' k y' y)
    {q : K.P} {h : K.le q p} {z : Sec.{v, u} (Tr L D M E) q h} (H : elS RA RB q h z) : SR RA RB q h h z z :=
  Loc.unit fun s k t kt => ⟨(H s k).2 t kt, NR_symm_self RA RB hA hB _ _ t kt (K.refl t) ((H s k).2 t kt)⟩

/-- The relation of the trees of one signature is symmetric and transitive at the stages below `q₀`. -/
structure TrPer (q₀ : K.P) : Prop where
  /-- Symmetry. -/
  symm : ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) {s' : K.P} {hs' : K.le s' p} (τ' : Tr L D M E s' hs')
    (t : K.P) (kt : K.le t s) (kt' : K.le t s'), K.le t q₀ → NR RA RB τ τ' t kt kt' → NR RA RB τ' τ t kt' kt
  /-- Transitivity. -/
  trans : ∀ {s₁ : K.P} {hs₁ : K.le s₁ p} (τ₁ : Tr L D M E s₁ hs₁) {s₂ : K.P} {hs₂ : K.le s₂ p}
    (τ₂ : Tr L D M E s₂ hs₂) {s₃ : K.P} {hs₃ : K.le s₃ p} (τ₃ : Tr L D M E s₃ hs₃) (t : K.P) (k₁ : K.le t s₁)
    (k₂ : K.le t s₂) (k₃ : K.le t s₃), K.le t q₀ → NR RA RB τ₁ τ₂ t k₁ k₂ → NR RA RB τ₂ τ₃ t k₂ k₃ →
    NR RA RB τ₁ τ₃ t k₁ k₃

/-- The relation of the trees of one signature is symmetric and transitive below `q₀`, when the relations of shapes
and of positions are symmetric and, below `q₀`, the relation of shapes is transitive, the relation of positions is
Euclidean at related shapes and stable under restriction, and every position of a shape is related, on a cover, to a
position of a related shape. -/
theorem TrPer.of_laws (q₀ : K.P) (hAs : ∀ t k k' x x', RA t k k' x x' → RA t k' k x' x)
    (hBs : ∀ s hs x d s' hs' x' d' t k k' y y', RB s hs x d s' hs' x' d' t k k' y y' →
      RB s' hs' x' d' s hs x d t k' k y' y)
    (hA : ∀ t (k₁ k₂ k₃ : K.le t p) x y z, K.le t q₀ → RA t k₁ k₂ x y → RA t k₂ k₃ y z → RA t k₁ k₃ x z)
    (hB : ∀ s₁ (hs₁ : K.le s₁ p) (x₁ : Sec.{v, u} L s₁ hs₁) (d₁ : D s₁ hs₁ x₁) s₂ (hs₂ : K.le s₂ p)
        (x₂ : Sec.{v, u} L s₂ hs₂) (d₂ : D s₂ hs₂ x₂) s₃ (hs₃ : K.le s₃ p) (x₃ : Sec.{v, u} L s₃ hs₃)
        (d₃ : D s₃ hs₃ x₃) t (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃) y₁ y₂ y₃, K.le t q₀ →
      RA t (K.trans k₁ hs₁) (K.trans k₂ hs₂) (rs x₁ k₁) (rs x₂ k₂) →
      RA t (K.trans k₂ hs₂) (K.trans k₃ hs₃) (rs x₂ k₂) (rs x₃ k₃) →
      RA t (K.trans k₁ hs₁) (K.trans k₃ hs₃) (rs x₁ k₁) (rs x₃ k₃) →
      RB s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ t k₁ k₂ y₁ y₂ → RB s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ t k₁ k₃ y₁ y₃ →
      RB s₂ hs₂ x₂ d₂ s₃ hs₃ x₃ d₃ t k₂ k₃ y₂ y₃)
    (hM : ∀ s₁ (hs₁ : K.le s₁ p) (x₁ : Sec.{v, u} L s₁ hs₁) (d₁ : D s₁ hs₁ x₁) s₃ (hs₃ : K.le s₃ p)
        (x₃ : Sec.{v, u} L s₃ hs₃) (d₃ : D s₃ hs₃ x₃) t (k₁ : K.le t s₁) (k₃ : K.le t s₃) y₁ y₃, K.le t q₀ →
      RB s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ t k₁ k₃ y₁ y₃ → ∀ w (kw : K.le w t),
      RB s₁ hs₁ x₁ d₁ s₃ hs₃ x₃ d₃ w (K.trans kw k₁) (K.trans kw k₃) (rs y₁ kw) (rs y₃ kw))
    (hT : ∀ s₁ (hs₁ : K.le s₁ p) (x₁ : Sec.{v, u} L s₁ hs₁) (d₁ : D s₁ hs₁ x₁) s₂ (hs₂ : K.le s₂ p)
        (x₂ : Sec.{v, u} L s₂ hs₂) (d₂ : D s₂ hs₂ x₂) t (k₁ : K.le t s₁) (k₂ : K.le t s₂), K.le t q₀ →
      RA t (K.trans k₁ hs₁) (K.trans k₂ hs₂) (rs x₁ k₁) (rs x₂ k₂) →
      ∀ y₁ : Sec.{v, u} (M s₁ hs₁ x₁ d₁) t k₁, E s₁ hs₁ x₁ d₁ t k₁ y₁ → Loc t (fun w kw =>
        ∃ y₂ : Sec.{v, u} (M s₂ hs₂ x₂ d₂) w (K.trans kw k₂), E s₂ hs₂ x₂ d₂ w _ y₂ ∧
          RB s₁ hs₁ x₁ d₁ s₂ hs₂ x₂ d₂ w (K.trans kw k₁) (K.trans kw k₂) (rs y₁ kw) y₂)) :
    TrPer (E := E) RA RB q₀ :=
  ⟨fun τ _ _ τ' t kt kt' _ H => NR_symm_self RA RB hAs hBs τ τ' t kt kt' H, NR_trans q₀ hA hB hM hT⟩

variable {RA RB}

/-- For two elements whose restrictions to `t` are related, the trees at any two stages are related below `t`. -/
theorem NR_of_SR {q₀ : K.P} (P : TrPer (E := E) RA RB q₀) {a b : K.P} {ha : K.le a p} {hb : K.le b p}
    {z : Sec.{v, u} (Tr L D M E) a ha} {z' : Sec.{v, u} (Tr L D M E) b hb} (hz : elS RA RB a ha z)
    (hz' : elS RA RB b hb z') {t : K.P} (ka : K.le t a) (kb : K.le t b) (hq : K.le t q₀)
    (H : SR RA RB t (K.trans ka ha) (K.trans kb hb) (rs z ka) (rs z' kb))
    (a' : K.P) (ka' : K.le a' a) (b' : K.P) (kb' : K.le b' b) (t' : K.P) (k : K.le t' a') (k' : K.le t' b')
    (kt : K.le t' t) : NR RA RB (z a' ka') (z' b' kb') t' k k' := by
  refine NR_loc RA RB _ _ _ _ _ (Loc.mono (fun t₁ k₁ G => ?_) (Loc.res H t' kt))
  have h₁ : K.le t₁ q₀ := K.trans k₁ (K.trans kt hq)
  have n1 := (hz a' ka').2 t₁ (K.trans k₁ k)
  have n2 := (G t₁ (K.refl t₁)).1
  have n3 := P.symm _ _ _ _ _ h₁ ((hz' b' kb').2 t₁ (K.trans k₁ k'))
  exact P.trans _ _ _ _ _ _ _ h₁ (P.trans _ _ _ _ _ _ _ h₁ n1 n2) n3

/-- An element among the trees is related to a gluing when it is related to its members. -/
theorem NR_gn_intro {q₀ : K.P} (P : TrPer (E := E) RA RB q₀) :
    ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs), elN RA RB τ → ∀ {s' : K.P} {hs' : K.le s' p}
      (C : Cover K s') (c : ∀ u (k : K.le u s'), C.C u k → Tr L D M E u (K.trans k hs')) (t : K.P)
      (kt : K.le t s) (kt' : K.le t s'), K.le t q₀ →
      (∀ u (ku : K.le u t) (m' : C.C u (K.trans ku kt')),
        NR RA RB τ (c u _ m') u (K.trans ku kt) (K.refl u)) →
      NR RA RB τ (.gn C c : Tr L D M E s' hs') t kt kt' := by
  intro s hs τ
  induction τ with
  | sup x d f _ => exact fun _ _ _ C c t kt kt' _ H => Loc.unit fun u ku m' => H u ku m'
  | @gn s₀ hs₀ C₁ c₁ ih =>
    intro hτ s' hs' C c t kt kt' hq H
    have L1 : ∀ {s₂ : K.P} {hs₂ : K.le s₂ p} (τ' : Tr L D M E s₂ hs₂) w (k : K.le w s₀) (k' : K.le w s₂),
        K.le w q₀ → NR RA RB (.gn C₁ c₁ : Tr L D M E s₀ hs₀) τ' w k k' →
        Loc w (fun v kv => ∀ m₁ : C₁.C v (K.trans kv k),
          NR RA RB (c₁ v _ m₁) τ' v (K.refl v) (K.trans kv k')) := by
      intro s₂ hs₂ τ' w k k' hw G
      cases τ' with
      | sup x₂ d₂ f₂ => exact G
      | gn C₂ c₂ =>
        exact Loc.mono (fun v kv Gv m₁ => ih v _ m₁ (hτ.1 v _ m₁) C₂ c₂ v _ _ (K.trans kv hw)
          (fun v' kv' m₂ => (Gv v' kv').1 m₁ m₂)) G
    refine Loc.unit (fun u ku w kw => ⟨fun m₁ m' => ?_, fun m₁ m' => ?_⟩)
    · have hw : K.le w q₀ := K.trans kw (K.trans ku hq)
      refine NR_loc RA RB _ _ _ _ _ (Loc.mono (fun v kv ⟨Gv, ⟨m₁'⟩⟩ => ?_)
        (Loc.and (L1 _ w _ _ hw (H w (K.trans kw ku) m')) (Loc.cover C₁ (K.trans kw (K.trans ku kt)))))
      exact P.trans _ _ _ _ _ _ _ (K.trans kv hw) (hτ.2 u _ v (K.trans kv kw) m₁ m₁') (Gv m₁')
    · have hw : K.le w q₀ := K.trans kw (K.trans ku hq)
      refine NR_loc RA RB _ _ _ _ _ (Loc.mono (fun v kv ⟨Gv, ⟨m₁'⟩⟩ => ?_)
        (Loc.and (Loc.res (L1 _ u _ _ (K.trans ku hq) (H u ku m')) w kw)
          (Loc.cover C₁ (K.trans kw (K.trans ku kt)))))
      exact P.trans _ _ _ _ _ _ _ (K.trans kv hw) (hτ.2 w _ v kv m₁ m₁') (Gv m₁')

/-! ### The amalgamation -/

/-- The amalgamation of a family of sections of trees over a cover: at every stage, the gluing of the trees of the
family at the stages of the cover. -/
def glS {q : K.P} {h : K.le q p} (V : Cover K q)
    (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} (Tr L D M E) s (K.trans k h)) : Sec.{v, u} (Tr L D M E) q h :=
  fun _ k => .gn (Cover.res k V) (fun u ku m => g u (K.trans ku k) m u (K.refl u))

section Glue

variable {q₀ : K.P} (P : TrPer (E := E) RA RB q₀) {q : K.P} {h : K.le q p} (hq : K.le q q₀) (V : Cover K q)
  (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} (Tr L D M E) s (K.trans k h))
  (hel : ∀ s k m, elS RA RB s (K.trans k h) (g s k m))
  (hc : ∀ s (k : K.le s q) (m : V.C s k) t (kt : K.le t s) (m' : V.C t (K.trans kt k)),
    SR RA RB t (K.trans kt (K.trans k h)) (K.trans (K.trans kt k) h) (rs (g s k m) kt) (g t (K.trans kt k) m'))

include P hq hel hc

/-- The trees of two members of a compatible family of elements, at any stages, are related. -/
theorem glS_key (u : K.P) (ku : K.le u q) (m : V.C u ku) (w : K.P) (kw : K.le w u) (m' : V.C w (K.trans kw ku))
    (a : K.P) (ka : K.le a u) (b : K.P) (kb : K.le b w) (t : K.P) (kta : K.le t a) (ktb : K.le t b) :
    NR RA RB (g u ku m a ka) (g w (K.trans kw ku) m' b kb) t kta ktb :=
  NR_of_SR P (hel u ku m) (hel w _ m') kw (K.refl w) (K.trans kw (K.trans ku hq)) (hc u ku m w kw m') a ka b kb t
    kta ktb (K.trans ktb kb)

/-- The amalgamation of a compatible family of elements is an element. -/
theorem glS_el : elS RA RB q h (glS V g) := fun _ k =>
  ⟨⟨fun u _ m => (hel u _ m u (K.refl u)).1, fun u _ w kw m m' =>
      glS_key (h := h) P hq V g hel hc u _ m w kw m' u (K.refl u) w (K.refl w) w kw (K.refl w)⟩,
    fun _ kt => Loc.unit fun u ku w kw =>
      ⟨fun m m' => glS_key (h := h) P hq V g hel hc u _ m w kw m' u (K.refl u) w (K.refl w) w kw (K.refl w),
        fun m m' => P.symm _ _ _ _ _ (K.trans kw (K.trans ku (K.trans kt (K.trans k hq))))
          (glS_key (h := h) P hq V g hel hc u _ m' w kw m u (K.refl u) w (K.refl w) w kw (K.refl w))⟩⟩

/-- The amalgamation restricts to the members of the family. -/
theorem glS_spec (s : K.P) (k : K.le s q) (m : V.C s k) :
    SR RA RB s (K.trans k h) (K.trans k h) (g s k m) (rs (glS (h := h) V g) k) :=
  Loc.unit fun s₁ k₁ t kt =>
    ⟨NR_gn_intro P _ (hel s k m s₁ k₁).1 _ _ t kt (K.refl t) (K.trans kt (K.trans k₁ (K.trans k hq)))
        (fun u ku m' => glS_key (h := h) P hq V g hel hc s k m u (K.trans ku (K.trans kt k₁)) m' s₁ k₁ u
          (K.refl u) u (K.trans ku kt) (K.refl u)),
      NR_gn_intro P _ (hel s k m t (K.trans kt k₁)).1 _ _ t (K.refl t) kt (K.trans kt (K.trans k₁ (K.trans k hq)))
        (fun u ku m' => glS_key (h := h) P hq V g hel hc s k m u (K.trans ku (K.trans kt k₁)) m' t
          (K.trans kt k₁) u (K.refl u) u ku (K.refl u))⟩

end Glue

/-! ### The node on sections -/

/-- The node on sections: at every stage, the node with the restriction of the shape `x` and, at a position, the
tree at its stage of the section `F` of subtrees. -/
def supS {q : K.P} {h : K.le q p} (x : Sec.{v, u} L q h) (d : ∀ s (k : K.le s q), D s (K.trans k h) (rs x k))
    (F : ∀ s (k : K.le s q) u (ku : K.le u s) (y : Sec.{v, u} (M s (K.trans k h) (rs x k) (d s k)) u ku),
      E s (K.trans k h) (rs x k) (d s k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k h))) :
    Sec.{v, u} (Tr L D M E) q h :=
  fun s k => .sup (rs x k) (d s k) (fun u ku y e => F s k u ku y e u (K.refl u))

section Sup

variable {q₀ : K.P} (P : TrPer (E := E) RA RB q₀) {q : K.P} {h : K.le q p} (hq : K.le q q₀)
  (x : Sec.{v, u} L q h) (d : ∀ s (k : K.le s q), D s (K.trans k h) (rs x k))
  (F : ∀ s (k : K.le s q) u (ku : K.le u s) (y : Sec.{v, u} (M s (K.trans k h) (rs x k) (d s k)) u ku),
    E s (K.trans k h) (rs x k) (d s k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k h)))
  (x' : Sec.{v, u} L q h) (d' : ∀ s (k : K.le s q), D s (K.trans k h) (rs x' k))
  (F' : ∀ s (k : K.le s q) u (ku : K.le u s) (y : Sec.{v, u} (M s (K.trans k h) (rs x' k) (d' s k)) u ku),
    E s (K.trans k h) (rs x' k) (d' s k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k h)))

include P hq

/-- The nodes of two sections `supS` at any two stages are related, when the shapes are related and the sections of
subtrees are elements and are related at related positions. -/
theorem supS_NR (hF : ∀ s k u ku y e, elS RA RB u (K.trans ku (K.trans k h)) (F s k u ku y e))
    (hF' : ∀ s k u ku y e, elS RA RB u (K.trans ku (K.trans k h)) (F' s k u ku y e))
    (hx : ∀ s (k : K.le s q), RA s (K.trans k h) (K.trans k h) (rs x k) (rs x' k))
    (hc : ∀ s (k : K.le s q) u (ku : K.le u s) y e s' (k' : K.le s' q) u' (ku' : K.le u' s') y' e' w
        (kw : K.le w u) (kw' : K.le w u'),
      RB s (K.trans k h) (rs x k) (d s k) s' (K.trans k' h) (rs x' k') (d' s' k') w (K.trans kw ku)
        (K.trans kw' ku') (rs y kw) (rs y' kw') →
      SR RA RB w (K.trans kw (K.trans ku (K.trans k h))) (K.trans kw' (K.trans ku' (K.trans k' h)))
        (rs (F s k u ku y e) kw) (rs (F' s' k' u' ku' y' e') kw'))
    (s : K.P) (k : K.le s q) (s' : K.P) (k' : K.le s' q) (t : K.P) (kt : K.le t s) (kt' : K.le t s') :
    NR RA RB (supS x d F s k) (supS x' d' F' s' k') t kt kt' :=
  Loc.unit fun u ku => ⟨hx u (K.trans (K.trans ku kt) k), fun w kw =>
    have hw : K.le w q₀ := K.trans kw (K.trans ku (K.trans kt (K.trans k hq)))
    ⟨fun y y' e e' r => NR_of_SR P (hF s k u _ y e) (hF' s' k' w _ y' e') kw (K.refl w) hw
        (hc s k u _ y e s' k' w _ y' e' w kw (K.refl w) r) u (K.refl u) w (K.refl w) w kw (K.refl w) (K.refl w),
      fun y y' e e' r => NR_of_SR P (hF s k w _ y e) (hF' s' k' u _ y' e') (K.refl w) kw hw
        (hc s k w _ y e s' k' u _ y' e' w (K.refl w) kw r) w (K.refl w) u (K.refl u) w (K.refl w) kw
        (K.refl w)⟩⟩

/-- The node on sections is an element, when the shape is related to itself and the sections of subtrees are
elements and are related at related positions. -/
theorem supS_el (hF : ∀ s k u ku y e, elS RA RB u (K.trans ku (K.trans k h)) (F s k u ku y e))
    (hx : ∀ s (k : K.le s q), RA s (K.trans k h) (K.trans k h) (rs x k) (rs x k))
    (hc : ∀ s (k : K.le s q) u (ku : K.le u s) y e s' (k' : K.le s' q) u' (ku' : K.le u' s') y' e' w
        (kw : K.le w u) (kw' : K.le w u'),
      RB s (K.trans k h) (rs x k) (d s k) s' (K.trans k' h) (rs x k') (d s' k') w (K.trans kw ku)
        (K.trans kw' ku') (rs y kw) (rs y' kw') →
      SR RA RB w (K.trans kw (K.trans ku (K.trans k h))) (K.trans kw' (K.trans ku' (K.trans k' h)))
        (rs (F s k u ku y e) kw) (rs (F s' k' u' ku' y' e') kw')) :
    elS RA RB q h (supS x d F) := fun s k =>
  ⟨⟨fun u ku y e => (hF s k u ku y e u (K.refl u)).1, fun u ku w kw y y' e e' r =>
      NR_of_SR P (hF s k u _ y e) (hF s k w _ y' e') kw (K.refl w) (K.trans kw (K.trans ku (K.trans k hq)))
        (hc s k u _ y e s k w _ y' e' w kw (K.refl w) r) u (K.refl u) w (K.refl w) w kw (K.refl w) (K.refl w)⟩,
    fun t kt => supS_NR P hq x d F x d F hF hF hx hc s k t (K.trans kt k) t kt (K.refl t)⟩

/-- Two nodes on sections are related, when the shapes are related and the sections of subtrees are elements and are
related at related positions. -/
theorem supS_SR (hF : ∀ s k u ku y e, elS RA RB u (K.trans ku (K.trans k h)) (F s k u ku y e))
    (hF' : ∀ s k u ku y e, elS RA RB u (K.trans ku (K.trans k h)) (F' s k u ku y e))
    (hx : ∀ s (k : K.le s q), RA s (K.trans k h) (K.trans k h) (rs x k) (rs x' k))
    (hc : ∀ s (k : K.le s q) u (ku : K.le u s) y e s' (k' : K.le s' q) u' (ku' : K.le u' s') y' e' w
        (kw : K.le w u) (kw' : K.le w u'),
      RB s (K.trans k h) (rs x k) (d s k) s' (K.trans k' h) (rs x' k') (d' s' k') w (K.trans kw ku)
        (K.trans kw' ku') (rs y kw) (rs y' kw') →
      SR RA RB w (K.trans kw (K.trans ku (K.trans k h))) (K.trans kw' (K.trans ku' (K.trans k' h)))
        (rs (F s k u ku y e) kw) (rs (F' s' k' u' ku' y' e') kw')) :
    SR RA RB q h h (supS x d F) (supS x' d' F') :=
  Loc.unit fun s k t kt =>
    ⟨supS_NR P hq x d F x' d' F' hF hF' hx hc s k t (K.trans kt k) t kt (K.refl t),
      supS_NR P hq x d F x' d' F' hF hF' hx hc t (K.trans kt k) s k t (K.refl t) kt⟩

end Sup

end El

/-! ## The cast -/

section Cast

variable {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u} (M q h x d) s k → Prop}
  {L' : ∀ q, K.le q p' → Type (max v u)} {D' : ∀ q (h : K.le q p'), Sec.{v, u} L' q h → Prop}
  {M' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h), D' q h x → ∀ s, K.le s q → Type (max v u)}
  {E' : ∀ q (h : K.le q p') (x : Sec.{v, u} L' q h) (d : D' q h x) s (k : K.le s q),
    Sec.{v, u} (M' q h x d) s k → Prop}
  (φ : ∀ s (hs : K.le s p) (hs' : K.le s p') (x : Sec.{v, u} L s hs), D s hs x → Sec.{v, u} L' s hs')
  (φD : ∀ s hs hs' x d, D' s hs' (φ s hs hs' x d))
  (ψ : ∀ s (hs : K.le s p) (hs' : K.le s p') (x : Sec.{v, u} L s hs) (d : D s hs x) u (k : K.le u s)
    (y' : Sec.{v, u} (M' s hs' (φ s hs hs' x d) (φD s hs hs' x d)) u k),
    E' s hs' (φ s hs hs' x d) (φD s hs hs' x d) u k y' → Sec.{v, u} (M s hs x d) u k)
  (ψE : ∀ s hs hs' x d u k y' e', E s hs x d u k (ψ s hs hs' x d u k y' e'))

/-- The cast of a tree along a map `φ` of the shapes of the domain into the domain and a map `ψ` of the positions of
the domain of the image of a shape to the positions of the domain of the shape: a node goes to the node of the image
shape whose subtree at a position is the cast of the subtree at the image of the position; a gluing goes to the
gluing of the casts. -/
def castT : {s : K.P} → {hs : K.le s p} → Tr L D M E s hs → (hs' : K.le s p') → Tr L' D' M' E' s hs'
  | s, hs, .sup x d f, hs' => .sup (φ s hs hs' x d) (φD s hs hs' x d) (fun u k y' e' =>
      castT (f u k (ψ s hs hs' x d u k y' e') (ψE s hs hs' x d u k y' e')) (K.trans k hs'))
  | _, _, .gn C c, hs' => .gn C (fun u k m => castT (c u k m) (K.trans k hs'))

/-- The cast of a section of trees. -/
def castS {q : K.P} {h : K.le q p} (z : Sec.{v, u} (Tr L D M E) q h) (h' : K.le q p') :
    Sec.{v, u} (Tr L' D' M' E') q h' :=
  fun s k => castT φ φD ψ ψE (z s k) (K.trans k h')

variable {RA : ShapeRel.{v, u} L L} {RB : PosRel.{v, u} M M} {RA' : ShapeRel.{v, u} L L'}
  {RB' : PosRel.{v, u} M M'} {RA'' : ShapeRel.{v, u} L' L'} {RB'' : PosRel.{v, u} M' M'} {q₀ : K.P}
  (hφ : ∀ s hs hs' x d u (ku : K.le u s),
    RA' u (K.trans ku hs) (K.trans ku hs') (rs x ku) (rs (φ s hs hs' x d) ku))
  (hψ : ∀ s hs hs' x d u (k : K.le u s) y' e' w (kw : K.le w u),
    RB' s hs x d s hs' (φ s hs hs' x d) (φD s hs hs' x d) w (K.trans kw k) (K.trans kw k)
      (rs (ψ s hs hs' x d u k y' e') kw) (rs y' kw))
  (hBB : ∀ s hs hs' x d w (k : K.le w s) (a b : Sec.{v, u} (M s hs x d) w k)
      (c : Sec.{v, u} (M' s hs' (φ s hs hs' x d) (φD s hs hs' x d)) w k),
    RB' s hs x d s hs' (φ s hs hs' x d) (φD s hs hs' x d) w k k a c →
    RB' s hs x d s hs' (φ s hs hs' x d) (φD s hs hs' x d) w k k b c → RB s hs x d s hs x d w k k a b)
  (hS : ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) {s' : K.P} {hs' : K.le s' p} (τ' : Tr L D M E s' hs')
    (t : K.P) (kt : K.le t s) (kt' : K.le t s'), K.le t q₀ → NR RA RB τ τ' t kt kt' → NR RA RB τ' τ t kt' kt)
  (hT : ∀ {s₁ : K.P} {hs₁ : K.le s₁ p} (τ₁ : Tr L D M E s₁ hs₁) {s₂ : K.P} {hs₂ : K.le s₂ p}
    (τ₂ : Tr L D M E s₂ hs₂) {s₃ : K.P} {hs₃ : K.le s₃ p'} (τ₃ : Tr L' D' M' E' s₃ hs₃) (t : K.P)
    (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃), K.le t q₀ → NR RA RB τ₁ τ₂ t k₁ k₂ →
    NR RA' RB' τ₂ τ₃ t k₂ k₃ → NR RA' RB' τ₁ τ₃ t k₁ k₃)

include hφ hψ hBB hS hT

/-- An element among the trees is related to its cast, at the stages below `q₀`, when `φ` and `ψ` are related to
their arguments (`hφ`, `hψ`), two positions of a shape related to one position of its image are related (`hBB`), and
the relation of the trees of the first signature is symmetric (`hS`) and composes with the relation of the trees of
the two signatures (`hT`). -/
theorem castT_NR : ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs), elN RA RB τ → ∀ (hs' : K.le s p') (t : K.P)
    (kt : K.le t s), K.le t q₀ → NR RA' RB' τ (castT φ φD ψ ψE τ hs') t kt kt := by
  intro s hs τ
  induction τ with
  | @sup s hs x d f ih =>
    intro hτ hs' t kt hq
    refine Loc.unit (fun u ku => ⟨hφ s hs hs' x d u _, fun w kw =>
      ⟨fun y y' e e' r => ?_, fun y y' e e' r => ?_⟩⟩)
    · have hw : K.le w q₀ := K.trans kw (K.trans ku hq)
      have r1 := hBB s hs hs' x d w _ _ _ _ r (hψ s hs hs' x d w _ y' e' w (K.refl w))
      have n1 := hτ.2 u _ w kw y _ e (ψE s hs hs' x d w _ y' e') r1
      exact hT _ _ _ w _ _ _ hw n1 (ih w _ _ _ (hτ.1 w _ _ _) _ w (K.refl w) hw)
    · have hw : K.le w q₀ := K.trans kw (K.trans ku hq)
      have r1 := hBB s hs hs' x d w _ _ _ _ (hψ s hs hs' x d u _ y' e' w kw) r
      have n1 := hτ.2 u _ w kw _ y (ψE s hs hs' x d u _ y' e') e r1
      exact hT _ _ _ w _ _ _ hw (hS _ _ w _ _ hw n1) (ih u _ _ _ (hτ.1 u _ _ _) _ w kw hw)
  | @gn s hs C c ih =>
    intro hτ hs' t kt hq
    refine Loc.unit (fun u ku w kw => ?_)
    have hw : K.le w q₀ := K.trans kw (K.trans ku hq)
    exact ⟨fun m m' => hT _ _ _ w _ _ _ hw (hτ.2 u _ w kw m m') (ih w _ m' (hτ.1 w _ m') _ w (K.refl w) hw),
      fun m m' => hT _ _ _ w _ _ _ hw (hS _ _ w _ _ hw (hτ.2 u _ w kw m' m))
        (ih u _ m' (hτ.1 u _ m') _ w kw hw)⟩

variable
  (hψ2 : ∀ s hs hs' x d u (ku : K.le u s) w (kw : K.le w u) y' y'' e' e'',
    RB'' s hs' (φ s hs hs' x d) (φD s hs hs' x d) s hs' (φ s hs hs' x d) (φD s hs hs' x d) w (K.trans kw ku)
      (K.trans kw ku) (rs y' kw) y'' →
    RB s hs x d s hs x d w (K.trans kw ku) (K.trans kw ku) (rs (ψ s hs hs' x d u ku y' e') kw)
      (ψ s hs hs' x d w (K.trans kw ku) y'' e''))
  (hE : ∀ {s₁ : K.P} {hs₁ : K.le s₁ p} (τ₁ : Tr L D M E s₁ hs₁) {s₂ : K.P} {hs₂ : K.le s₂ p'}
    (τ₂ : Tr L' D' M' E' s₂ hs₂) {s₃ : K.P} {hs₃ : K.le s₃ p'} (τ₃ : Tr L' D' M' E' s₃ hs₃) (t : K.P)
    (k₁ : K.le t s₁) (k₂ : K.le t s₂) (k₃ : K.le t s₃), K.le t q₀ → NR RA' RB' τ₁ τ₂ t k₁ k₂ →
    NR RA' RB' τ₁ τ₃ t k₁ k₃ → NR RA'' RB'' τ₂ τ₃ t k₂ k₃)

include hE

/-- The casts of two related elements among the trees are related, when moreover the relation of the trees of the
two signatures is Euclidean (`hE`). -/
theorem castT_congr {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs) (hτ : elN RA RB τ) {s₂ : K.P} {hs₂ : K.le s₂ p}
    (τ₂ : Tr L D M E s₂ hs₂) (hτ₂ : elN RA RB τ₂) (hs' : K.le s p') (hs₂' : K.le s₂ p') (t : K.P) (kt : K.le t s)
    (kt₂ : K.le t s₂) (hq : K.le t q₀) (H : NR RA RB τ τ₂ t kt kt₂) :
    NR RA'' RB'' (castT φ φD ψ ψE τ hs') (castT φ φD ψ ψE τ₂ hs₂') t kt kt₂ :=
  hE _ _ _ t _ _ _ hq (castT_NR φ φD ψ ψE hφ hψ hBB hS hT τ hτ hs' t kt hq)
    (hT _ _ _ t _ _ _ hq H (castT_NR φ φD ψ ψE hφ hψ hBB hS hT τ₂ hτ₂ hs₂' t kt₂ hq))

include hψ2

/-- The cast of an element among the trees at a stage below `q₀` is an element, when moreover `ψ` sends related
positions to related positions (`hψ2`). -/
theorem castT_el : ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs), elN RA RB τ → ∀ (hs' : K.le s p'),
    K.le s q₀ → elN RA'' RB'' (castT φ φD ψ ψE τ hs') := by
  intro s hs τ
  induction τ with
  | @sup s hs x d f ih =>
    intro hτ hs' hq
    exact ⟨fun u k y' e' => ih u k _ _ (hτ.1 u k _ _) _ (K.trans k hq), fun u ku w kw y' y'' e' e'' r =>
      castT_congr φ φD ψ ψE hφ hψ hBB hS hT hE _ (hτ.1 u _ _ _) _ (hτ.1 w _ _ _) _ _ w kw (K.refl w)
        (K.trans kw (K.trans ku hq)) (hτ.2 u ku w kw _ _ _ _ (hψ2 s hs hs' x d u ku w kw y' y'' e' e'' r))⟩
  | @gn s hs C c ih =>
    intro hτ hs' hq
    exact ⟨fun u k m => ih u k m (hτ.1 u k m) _ (K.trans k hq), fun u ku w kw m m' =>
      castT_congr φ φD ψ ψE hφ hψ hBB hS hT hE _ (hτ.1 u _ m) _ (hτ.1 w _ m') _ _ w kw (K.refl w)
        (K.trans kw (K.trans ku hq)) (hτ.2 u ku w kw m m')⟩

omit hψ2 hE in
/-- An element among the sections of trees is related to its cast. -/
theorem castS_SR {q : K.P} {h : K.le q p} {z : Sec.{v, u} (Tr L D M E) q h} (hz : elS RA RB q h z)
    (h' : K.le q p') (hq : K.le q q₀) : SR RA' RB' q h h' z (castS φ φD ψ ψE z h') :=
  Loc.unit fun s k t kt =>
    have ht : K.le t q₀ := K.trans kt (K.trans k hq)
    ⟨hT _ _ _ t _ _ _ ht ((hz s k).2 t kt)
        (castT_NR φ φD ψ ψE hφ hψ hBB hS hT _ (hz t _).1 _ t (K.refl t) ht),
      hT _ _ _ t _ _ _ ht (hS _ _ t _ _ ht ((hz s k).2 t kt))
        (castT_NR φ φD ψ ψE hφ hψ hBB hS hT _ (hz s k).1 _ t kt ht)⟩

/-- The cast of an element among the sections of trees is an element. -/
theorem castS_el {q : K.P} {h : K.le q p} {z : Sec.{v, u} (Tr L D M E) q h} (hz : elS RA RB q h z)
    (h' : K.le q p') (hq : K.le q q₀) : elS RA'' RB'' q h' (castS φ φD ψ ψE z h') :=
  fun s k => ⟨castT_el φ φD ψ ψE hφ hψ hBB hS hT hψ2 hE _ (hz s k).1 _ (K.trans k hq), fun t kt =>
    castT_congr φ φD ψ ψE hφ hψ hBB hS hT hE _ (hz s k).1 _ (hz t _).1 _ _ t kt (K.refl t)
      (K.trans kt (K.trans k hq)) ((hz s k).2 t kt)⟩

end Cast

end Sheaf.Glue
