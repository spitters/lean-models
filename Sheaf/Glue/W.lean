/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.Cast

/-!
# The universe of sheaves with gluing: the constructor of the W-type

Let `w D a b E` be a W-type of the universe (`Sheaf/Glue/Cast.lean`): `a` is the code of shapes and `b` the family of
the codes of positions. Its elements are the hereditarily coherent sections of the trees of `Sheaf/Glue/Tree.lean`.

* `Cd.wsup`: the node on elements. Its arguments are a shape `x`, an element of `a` at a stage `q`, and, for every
  position of a restriction of `x` at a later stage, a section of subtrees.
* `Cd.wsup_el`: the node is an element, when the sections of subtrees are elements and are related at related
  positions.
* `Cd.wsup_rel`: the node respects the relation: two nodes are related, when their shapes are related and their
  sections of subtrees are elements and are related at related positions.
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K] {Bs : Base.{v, u} K} [Base.Strict Bs]

namespace Cd

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u} (M q h x d) s k → Prop}
  {a : Cd Bs p L} {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}
  (o : Ok (.w D a b E)) {q : K.P} {h : K.le q p}

include o in
/-- The restrictions of an element of the code of shapes are in the domain of the W-type. -/
theorem wdom {x : Sec.{v, u} L q h} (hx : el a q h x) (s : K.P) (k : K.le s q) : D s (K.trans k h) (rs x k) :=
  (o.2.1 _ _ _).2 (el_mono a hx s k)

/-- The node on elements: the shape `x` and, for every position of a restriction of `x` at a later stage, a section
of subtrees. -/
def wsup (x : Sec.{v, u} L q h) (hx : el a q h x)
    (F : ∀ s (k : K.le s q) u (ku : K.le u s) (y : Sec.{v, u} (M s (K.trans k h) (rs x k) (wdom o hx s k)) u ku),
      E s (K.trans k h) (rs x k) (wdom o hx s k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k h))) :
    Sec.{v, u} (Tr L D M E) q h :=
  supS x (wdom o hx) F

/-- The node is an element of the W-type, when the sections of subtrees are elements and are related at related
positions. -/
theorem wsup_el (x : Sec.{v, u} L q h) (hx : el a q h x)
    (F : ∀ s (k : K.le s q) u (ku : K.le u s) (y : Sec.{v, u} (M s (K.trans k h) (rs x k) (wdom o hx s k)) u ku),
      E s (K.trans k h) (rs x k) (wdom o hx s k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k h)))
    (hF : ∀ s k u ku y e, el (.w D a b E) u (K.trans ku (K.trans k h)) (F s k u ku y e))
    (hc : ∀ s (k : K.le s q) u (ku : K.le u s) y e s' (k' : K.le s' q) u' (ku' : K.le u' s') y' e' w
        (kw : K.le w u) (kw' : K.le w u'),
      rel (b s (K.trans k h) (rs x k) (wdom o hx s k)) (b s' (K.trans k' h) (rs x k') (wdom o hx s' k')) w
        (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw') →
      rel (.w D a b E) (.w D a b E) w (K.trans kw (K.trans ku (K.trans k h)))
        (K.trans kw' (K.trans ku' (K.trans k' h))) (rs (F s k u ku y e) kw) (rs (F s' k' u' ku' y' e') kw')) :
    el (.w D a b E) q h (wsup o x hx F) :=
  supS_el (w_per o q) (K.refl q) x (wdom o hx) F hF (fun s k => rel_mono a a q h h x x (el_rel a hx) s k) hc

/-- The node respects the relation: two nodes are related, when their shapes are related and their sections of
subtrees are elements and are related at related positions. -/
theorem wsup_rel (x : Sec.{v, u} L q h) (hx : el a q h x)
    (F : ∀ s (k : K.le s q) u (ku : K.le u s) (y : Sec.{v, u} (M s (K.trans k h) (rs x k) (wdom o hx s k)) u ku),
      E s (K.trans k h) (rs x k) (wdom o hx s k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k h)))
    (x' : Sec.{v, u} L q h) (hx' : el a q h x')
    (F' : ∀ s (k : K.le s q) u (ku : K.le u s)
      (y : Sec.{v, u} (M s (K.trans k h) (rs x' k) (wdom o hx' s k)) u ku),
      E s (K.trans k h) (rs x' k) (wdom o hx' s k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k h)))
    (hF : ∀ s k u ku y e, el (.w D a b E) u (K.trans ku (K.trans k h)) (F s k u ku y e))
    (hF' : ∀ s k u ku y e, el (.w D a b E) u (K.trans ku (K.trans k h)) (F' s k u ku y e))
    (r : rel a a q h h x x')
    (hc : ∀ s (k : K.le s q) u (ku : K.le u s) y e s' (k' : K.le s' q) u' (ku' : K.le u' s') y' e' w
        (kw : K.le w u) (kw' : K.le w u'),
      rel (b s (K.trans k h) (rs x k) (wdom o hx s k)) (b s' (K.trans k' h) (rs x' k') (wdom o hx' s' k')) w
        (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw') →
      rel (.w D a b E) (.w D a b E) w (K.trans kw (K.trans ku (K.trans k h)))
        (K.trans kw' (K.trans ku' (K.trans k' h))) (rs (F s k u ku y e) kw) (rs (F' s' k' u' ku' y' e') kw')) :
    rel (.w D a b E) (.w D a b E) q h h (wsup o x hx F) (wsup o x' hx' F') :=
  supS_SR (w_per o q) (K.refl q) x (wdom o hx) F x' (wdom o hx') F' hF hF'
    (fun s k => rel_mono a a q h h x x' r s k) hc

end Cd

end Sheaf.Glue
