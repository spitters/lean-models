/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.W
import Sheaf.Glue.TreeFold
import Sheaf.Glue.Quotient

/-!
# The universe of sheaves with gluing: the eliminations of the W-type

Let `w D a b E` be a W-type of the universe (`Sheaf/Glue/Cast.lean`) and `c` a code of the universe at the same
stage. This file has the recursor of the W-type into `c`, the inversion of the node and the induction principle for
the predicates on the elements of the W-type.

* `Cd.WGood`, `Cd.WAlg`: an algebra for the W-type in a code, stated with the relations of the codes. The step takes
  a shape at a stage and a result for every position of the shape at every later stage; on the families of elements
  of `c` that respect the relation of positions its value is an element of `c`, and it respects the relations.
* `Cd.wrec`: the recursor, the fold of the trees (`Sheaf/Glue/TreeFold.lean`) into the sheaf of the elements of `c`.
  It sends elements to elements (`Cd.wrec_el`), respects the relation (`Cd.wrec_rel`), commutes with restriction
  (`Cd.wrec_res`) and computes at the node (`Cd.wrec_sup`), up to the relation of `c`.
* `Cd.WVal`, `Cd.wrec_unique`: a raw element of `c` that is a value of the recursor at an element is related to the
  recursor; the values are closed under the computation rule (`Cd.wval_sup`) and under gluing (`Cd.wval_gl`).
* `Cd.w_locally_sup`: the inversion, every element of the W-type is, on a cover, related to a node.
* `Cd.w_ind`: the induction principle, a predicate on the elements that respects the relation, is local and holds
  at the nodes whose sections of subtrees satisfy it holds at every element.
* `Cd.wrec_ext`: a map of the elements of the W-type into `c` that respects the relation, commutes with restriction
  and satisfies the computation rule is related to the recursor at every element.
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K] {Bs : Base.{v, u} K} [Base.Strict Bs]

namespace Cd

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {N : ∀ q, K.le q p → Type (max v u)}

/-! ## Algebras in a code -/

/-- A family of results in the code `c` for the positions of a shape is good: the results are elements of `c`, and
the results at a position and at a related position of a later stage are related. -/
def WGood {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
      Sec.{v, u} (M q h x d) s k → Prop}
    (b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)) (c : Cd Bs p N)
    {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (d : D s hs x)
    (φ : ∀ u (ku : K.le u s) (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y →
      Sec.{v, u} N u (K.trans ku hs)) : Prop :=
  (∀ u (ku : K.le u s) y e, el c u (K.trans ku hs) (φ u ku y e)) ∧
  ∀ u (ku : K.le u s) w (kw : K.le w u) (y : Sec.{v, u} (M s hs x d) u ku)
    (y' : Sec.{v, u} (M s hs x d) w (K.trans kw ku)) (e : E s hs x d u ku y) (e' : E s hs x d w _ y'),
    rel (b s hs x d) (b s hs x d) w (K.trans kw ku) (K.trans kw ku) (rs y kw) y' →
    rel c c w (K.trans kw (K.trans ku hs)) (K.trans kw (K.trans ku hs)) (rs (φ u ku y e) kw)
      (φ w (K.trans kw ku) y' e')

/-- An algebra for the W-type `w D a b E` in the code `c`. The step takes a shape at a stage and a result, a raw
element of `c`, for every position of the shape at every later stage. -/
structure WAlg (a : Cd Bs p L) (b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d))
    (E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
      Sec.{v, u} (M q h x d) s k → Prop) (c : Cd Bs p N) where
  /-- The step. -/
  step : ∀ s (hs : K.le s p) (x : Sec.{v, u} L s hs) (d : D s hs x),
    (∀ u (ku : K.le u s) (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y → Sec.{v, u} N u (K.trans ku hs)) →
    Sec.{v, u} N s hs
  /-- The step at a good family is an element of `c`. -/
  step_el : ∀ s hs x d φ, WGood (E := E) b c x d φ → el c s hs (step s hs x d φ)
  /-- The steps at two shapes are related at a stage `t` below the stages of both, when below `t` the shapes are
  related and the results at a stage and at a later stage are related at related positions, in both directions. -/
  step_rel : ∀ s hs x d φ s' hs' x' d' φ' t (kt : K.le t s) (kt' : K.le t s'),
    WGood (E := E) b c x d φ → WGood (E := E) b c x' d' φ' →
    (∀ u (ku : K.le u t), rel a a u (K.trans (K.trans ku kt) hs) (K.trans (K.trans ku kt') hs')
      (rs x (K.trans ku kt)) (rs x' (K.trans ku kt'))) →
    (∀ u (ku : K.le u t) w (kw : K.le w u),
      (∀ (y : Sec.{v, u} (M s hs x d) u (K.trans ku kt))
          (y' : Sec.{v, u} (M s' hs' x' d') w (K.trans kw (K.trans ku kt')))
          (e : E s hs x d u _ y) (e' : E s' hs' x' d' w _ y'),
        rel (b s hs x d) (b s' hs' x' d') w (K.trans kw (K.trans ku kt)) (K.trans kw (K.trans ku kt'))
          (rs y kw) y' →
        rel c c w (K.trans kw (K.trans (K.trans ku kt) hs)) (K.trans kw (K.trans (K.trans ku kt) hs))
          (rs (φ u _ y e) kw) (φ' w _ y' e')) ∧
      (∀ (y : Sec.{v, u} (M s hs x d) w (K.trans kw (K.trans ku kt)))
          (y' : Sec.{v, u} (M s' hs' x' d') u (K.trans ku kt'))
          (e : E s hs x d w _ y) (e' : E s' hs' x' d' u _ y'),
        rel (b s hs x d) (b s' hs' x' d') w (K.trans kw (K.trans ku kt)) (K.trans kw (K.trans ku kt'))
          y (rs y' kw) →
        rel c c w (K.trans (K.trans kw (K.trans ku kt)) hs) (K.trans (K.trans kw (K.trans ku kt)) hs)
          (φ w _ y e) (rs (φ' u _ y' e') kw))) →
    rel c c t (K.trans kt hs) (K.trans kt hs) (rs (step s hs x d φ) kt) (rs (step s' hs' x' d' φ') kt')

variable {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u} (M q h x d) s k → Prop}
  {a : Cd Bs p L} {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}
  {c : Cd Bs p N} (S : Base.Amalg Bs) (oc : Ok c) (A : WAlg a b E c)

/-- An algebra in a code is an algebra of the trees in the sheaf of the elements of the code. -/
def WAlg.toAlg : Alg (E := E) (qTarget S oc) (WA a a) (WB b b) p where
  step := A.step
  step_el := fun s hs x d φ _ g => A.step_el s hs x d φ g
  step_rel := fun s hs x d φ s' hs' x' d' φ' t kt kt' _ g g' hA hB =>
    A.step_rel s hs x d φ s' hs' x' d' φ' t kt kt' g g' hA hB

/-! ## The recursor -/

section Rec

variable {q : K.P} {h : K.le q p}

/-- The recursor of the W-type into a code of the universe: the fold of the trees, with the amalgamation of the
code at the gluing nodes. -/
def wrec (z : Sec.{v, u} (Tr L D M E) q h) (hz : el (.w D a b E) q h z) : Sec.{v, u} N q h :=
  foldTS (A.toAlg S oc) z hz h

/-- The recursor at an element of the W-type is an element of the code. -/
theorem wrec_el {z : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z) : el c q h (wrec S oc A z hz) :=
  foldTS_el (A.toAlg S oc) hz h

/-- The recursor respects the relation of the W-type. -/
theorem wrec_rel {z z' : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z)
    (hz' : el (.w D a b E) q h z') (H : rel (.w D a b E) (.w D a b E) q h h z z') :
    rel c c q h h (wrec S oc A z hz) (wrec S oc A z' hz') :=
  foldTS_resp (A.toAlg S oc) hz hz' h H

/-- The recursor commutes with restriction, up to the relation of the code. -/
theorem wrec_res {z : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z) (s : K.P) (k : K.le s q) :
    rel c c s (K.trans k h) (K.trans k h) (rs (wrec S oc A z hz) k)
      (wrec S oc A (rs z k) (el_mono (.w D a b E) hz s k)) :=
  foldTS_res (A.toAlg S oc) hz h s k

/-- The computation rule: the recursor at the node with the shape `x` and the sections of subtrees `F` is related
to the step at `x` and the family of the recursors at the sections of subtrees. -/
theorem wrec_sup (o : Ok (.w D a b E)) (x : Sec.{v, u} L q h) (hx : el a q h x)
    (F : ∀ s (k : K.le s q) u (ku : K.le u s) (y : Sec.{v, u} (M s (K.trans k h) (rs x k) (wdom o hx s k)) u ku),
      E s (K.trans k h) (rs x k) (wdom o hx s k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k h)))
    (hF : ∀ s k u ku y e, el (.w D a b E) u (K.trans ku (K.trans k h)) (F s k u ku y e))
    (hc : ∀ s (k : K.le s q) u (ku : K.le u s) y e s' (k' : K.le s' q) u' (ku' : K.le u' s') y' e' w
        (kw : K.le w u) (kw' : K.le w u'),
      rel (b s (K.trans k h) (rs x k) (wdom o hx s k)) (b s' (K.trans k' h) (rs x k') (wdom o hx s' k')) w
        (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw') →
      rel (.w D a b E) (.w D a b E) w (K.trans kw (K.trans ku (K.trans k h)))
        (K.trans kw' (K.trans ku' (K.trans k' h))) (rs (F s k u ku y e) kw) (rs (F s' k' u' ku' y' e') kw')) :
    rel c c q h h (wrec S oc A (wsup o x hx F) (wsup_el o x hx F hF hc))
      (A.step q h x (wdom o hx q (K.refl q)) (fun u ku y e =>
        wrec S oc A (F q (K.refl q) u ku y e) (hF q (K.refl q) u ku y e))) :=
  foldTS_sup (A.toAlg S oc) h x (wdom o hx) F hF (fun s k => rel_mono a a q h h x x (el_rel a hx) s k) hc
    (wsup_el o x hx F hF hc)

/-! ### Uniqueness -/

/-- A raw element of the code is a value of the recursor at a section of trees: its restriction to every stage is a
value of the fold at the tree of that stage (`Img`), that is, hereditarily, the step at a good family of values of
the subtrees or the amalgamation of values of the members of a gluing, up to the relation of the code. -/
def WVal (z : Sec.{v, u} (Tr L D M E) q h) (y : Sec.{v, u} N q h) : Prop :=
  ImgS (A.toAlg S oc) z y

/-- The recursor at an element is a value at that element. -/
theorem wrec_val {z : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z) :
    WVal S oc A z (wrec S oc A z hz) :=
  ImgS_fold (A.toAlg S oc) hz h

/-- Uniqueness: a value of the recursor at an element of the W-type is related to the recursor. -/
theorem wrec_unique {z : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z) (y : Sec.{v, u} N q h)
    (I : WVal S oc A z y) : rel c c q h h y (wrec S oc A z hz) :=
  foldTS_unique (A.toAlg S oc) hz h y I

/-- Two values of the recursor at an element of the W-type are related. -/
theorem wval_unique {z : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z) (y y' : Sec.{v, u} N q h)
    (I : WVal S oc A z y) (I' : WVal S oc A z y') : rel c c q h h y y' :=
  ImgS_unique (A.toAlg S oc) hz h y y' I I'

/-- The values are closed under the computation rule: a raw element whose restriction to every stage is related to
the step at a good family of values of the sections of subtrees is a value at the node. -/
theorem wval_sup (o : Ok (.w D a b E)) (x : Sec.{v, u} L q h) (hx : el a q h x)
    (F : ∀ s (k : K.le s q) u (ku : K.le u s) (y : Sec.{v, u} (M s (K.trans k h) (rs x k) (wdom o hx s k)) u ku),
      E s (K.trans k h) (rs x k) (wdom o hx s k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k h)))
    (G : ∀ s (k : K.le s q) u (ku : K.le u s) (y : Sec.{v, u} (M s (K.trans k h) (rs x k) (wdom o hx s k)) u ku),
      E s (K.trans k h) (rs x k) (wdom o hx s k) u ku y → Sec.{v, u} N u (K.trans ku (K.trans k h)))
    (hG : ∀ s k, WGood b c (rs x k) (wdom o hx s k) (G s k))
    (hI : ∀ s k u ku y e, WVal S oc A (F s k u ku y e) (G s k u ku y e))
    (y : Sec.{v, u} N q h)
    (hy : ∀ s (k : K.le s q), rel c c s (K.trans k h) (K.trans k h)
      (A.step s (K.trans k h) (rs x k) (wdom o hx s k) (G s k)) (rs y k)) :
    WVal S oc A (wsup o x hx F) y :=
  ImgS_supS (A.toAlg S oc) x (wdom o hx) F G hG hI y hy

/-- The values are closed under gluing: a raw element whose restrictions to the stages of a cover are related to
values at the members of a family is a value at the amalgamation of the family in the W-type. -/
theorem wval_gl {V : Cover K q} (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} (Tr L D M E) s (K.trans k h))
    (G : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} N s (K.trans k h))
    (hI : ∀ s k m, WVal S oc A (g s k m) (G s k m)) (y : Sec.{v, u} N q h)
    (hy : ∀ s (k : K.le s q) (m : V.C s k), rel c c s (K.trans k h) (K.trans k h) (G s k m) (rs y k)) :
    WVal S oc A (glS (h := h) V g) y :=
  ImgS_glS (A.toAlg S oc) g G hI y hy

end Rec

/-! ## Inversion: every element is locally a node -/

section Inv

variable (o : Ok (.w D a b E))

/-- The hypotheses of the node on a family of sections of subtrees (`Cd.wsup_el`): the sections are elements of the
W-type and are related at related positions. -/
def WCoh {q : K.P} {h : K.le q p} (x : Sec.{v, u} L q h) (hx : el a q h x)
    (F : ∀ s (k : K.le s q) u (ku : K.le u s) (y : Sec.{v, u} (M s (K.trans k h) (rs x k) (wdom o hx s k)) u ku),
      E s (K.trans k h) (rs x k) (wdom o hx s k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k h))) :
    Prop :=
  (∀ s k u ku y e, el (.w D a b E) u (K.trans ku (K.trans k h)) (F s k u ku y e)) ∧
  ∀ s (k : K.le s q) u (ku : K.le u s) y e s' (k' : K.le s' q) u' (ku' : K.le u' s') y' e' w
      (kw : K.le w u) (kw' : K.le w u'),
    rel (b s (K.trans k h) (rs x k) (wdom o hx s k)) (b s' (K.trans k' h) (rs x k') (wdom o hx s' k')) w
      (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw') →
    rel (.w D a b E) (.w D a b E) w (K.trans kw (K.trans ku (K.trans k h)))
      (K.trans kw' (K.trans ku' (K.trans k' h))) (rs (F s k u ku y e) kw) (rs (F s' k' u' ku' y' e') kw')

section Node

variable {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} {d : D s hs x}
  (f : ∀ u (k : K.le u s) (y : Sec.{v, u} (M s hs x d) u k), E s hs x d u k y → Tr L D M E u (K.trans k hs))

/-- The section of subtrees of a node of a tree at a position: at every later stage, the subtree at the
restriction of the position. -/
def wsub {u : K.P} {ku : K.le u s} (y : Sec.{v, u} (M s hs x d) u ku) (ey : el (b s hs x d) u ku y) :
    Sec.{v, u} (Tr L D M E) u (K.trans ku hs) :=
  fun w kw => f w (K.trans kw ku) (rs y kw) ((o.2.2.2.2.1 _ _ _ _ _ _ _).2 (el_mono _ ey w kw))

variable {f}

/-- The section of subtrees of a node that is an element is an element of the W-type. -/
theorem wsub_el (e : elN (WA a a) (WB b b) (.sup x d f)) {u : K.P} {ku : K.le u s}
    (y : Sec.{v, u} (M s hs x d) u ku) (ey : el (b s hs x d) u ku y) :
    el (.w D a b E) u (K.trans ku hs) (wsub o f y ey) :=
  fun w kw => ⟨e.1 _ _ _ _, fun t kt => e.2 w _ t kt (rs y kw) (rs y (K.trans kt kw)) _ _
    (rel_mono _ _ _ _ _ _ _ (el_rel _ ey) t (K.trans kt kw))⟩

/-- The sections of subtrees of a node that is an element are related at related positions. -/
theorem wsub_rel (e : elN (WA a a) (WB b b) (.sup x d f)) {u : K.P} {ku : K.le u s}
    {y : Sec.{v, u} (M s hs x d) u ku} (ey : el (b s hs x d) u ku y) {u' : K.P} {ku' : K.le u' s}
    {y' : Sec.{v, u} (M s hs x d) u' ku'} (ey' : el (b s hs x d) u' ku' y') (w : K.P) (kw : K.le w u)
    (kw' : K.le w u')
    (r : rel (b s hs x d) (b s hs x d) w (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw')) :
    rel (.w D a b E) (.w D a b E) w (K.trans kw (K.trans ku hs)) (K.trans kw' (K.trans ku' hs))
      (rs (wsub o f y ey) kw) (rs (wsub o f y' ey') kw') :=
  Loc.unit fun v kv t kt =>
    ⟨e.2 v _ t kt (rs y (K.trans kv kw)) (rs y' (K.trans (K.trans kt kv) kw')) _ _
        (rel_mono _ _ w _ _ _ _ r t (K.trans kt kv)),
      (w_per o t).symm _ _ t _ _ (K.refl t)
        (e.2 v _ t kt (rs y' (K.trans kv kw')) (rs y (K.trans (K.trans kt kv) kw)) _ _
          (rel_symm _ _ (rel_mono _ _ w _ _ _ _ r t (K.trans kt kv))))⟩

variable (hx : el a s hs x)

include o hx in
/-- The codes of positions of two restrictions of an element of the code of shapes are equal. -/
theorem wpos_eq {s₁ : K.P} (k₁ : K.le s₁ s) (d₁ : D s₁ (K.trans k₁ hs) (rs x k₁)) {s₂ : K.P} (k₂ : K.le s₂ s)
    (d₂ : D s₂ (K.trans k₂ hs) (rs x k₂)) (w : K.P) (kw₁ : K.le w s₁) (kw₂ : K.le w s₂) :
    eq (b s₁ (K.trans k₁ hs) (rs x k₁) d₁) (b s₂ (K.trans k₂ hs) (rs x k₂) d₂) w kw₁ kw₂ :=
  coh2 o.2.1 o.2.2.2.1 _ _ _ d₁ _ _ _ d₂ w kw₁ kw₂ (rel_mono a a s hs hs x x (el_rel a hx) w (K.trans kw₁ k₁))

variable (d)

/-- The cast of a position of a restriction of a shape to a position of the shape. -/
def wpos {s' : K.P} (k : K.le s' s) {u : K.P} (ku : K.le u s')
    (y : Sec.{v, u} (M s' (K.trans k hs) (rs x k) (wdom o hx s' k)) u ku)
    (e : E s' (K.trans k hs) (rs x k) (wdom o hx s' k) u ku y) : Sec.{v, u} (M s hs x d) u (K.trans ku k) :=
  coe S (o.2.2.1 _ _ _ _) (o.2.2.1 _ _ _ _) (wpos_eq o hx k (wdom o hx s' k) (K.refl s) d u ku (K.trans ku k)) y
    ((o.2.2.2.2.1 _ _ _ _ _ _ _).1 e)

/-- The cast of a position is an element of the code of positions of the shape. -/
theorem wpos_el {s' : K.P} (k : K.le s' s) {u : K.P} (ku : K.le u s')
    (y : Sec.{v, u} (M s' (K.trans k hs) (rs x k) (wdom o hx s' k)) u ku)
    (e : E s' (K.trans k hs) (rs x k) (wdom o hx s' k) u ku y) :
    el (b s hs x d) u (K.trans ku k) (wpos S o d hx k ku y e) :=
  coe_el S _ _ _ _

/-- A position is related to its cast. -/
theorem wpos_rel {s' : K.P} (k : K.le s' s) {u : K.P} (ku : K.le u s')
    (y : Sec.{v, u} (M s' (K.trans k hs) (rs x k) (wdom o hx s' k)) u ku)
    (e : E s' (K.trans k hs) (rs x k) (wdom o hx s' k) u ku y) :
    rel (b s' (K.trans k hs) (rs x k) (wdom o hx s' k)) (b s hs x d) u ku (K.trans ku k) y
      (wpos S o d hx k ku y e) :=
  coe_rel S _ _ _ _

variable (f) in
/-- The sections of subtrees of a node of a tree, as the argument of the node on elements: at a position of a
restriction of the shape, the section of subtrees at the cast of the position. -/
def wnode : ∀ s' (k : K.le s' s) u (ku : K.le u s')
    (y : Sec.{v, u} (M s' (K.trans k hs) (rs x k) (wdom o hx s' k)) u ku),
    E s' (K.trans k hs) (rs x k) (wdom o hx s' k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k hs)) :=
  fun _ k _ ku y e => wsub o f (wpos S o d hx k ku y e) (wpos_el S o d hx k ku y e)

/-- The sections of subtrees of a node that is an element satisfy the hypotheses of the node on elements. -/
theorem wnode_coh (e : elN (WA a a) (WB b b) (.sup x d f)) : WCoh o x hx (wnode S o d f hx) :=
  ⟨fun _ _ _ _ _ _ => wsub_el o e _ _, fun s₁ k₁ u₁ ku₁ y₁ e₁ s₂ k₂ u₂ ku₂ y₂ e₂ w kw kw' r =>
    wsub_rel o e _ _ w kw kw'
      (rel_trans _ _ _ (eq_symm _ _ (wpos_eq o hx k₁ (wdom o hx s₁ k₁) (K.refl s) d w _ _))
        (wpos_eq o hx k₁ (wdom o hx s₁ k₁) (K.refl s) d w _ _)
        (rel_symm _ _ (rel_mono _ _ u₁ _ _ _ _ (wpos_rel S o d hx k₁ ku₁ y₁ e₁) w kw))
        (rel_trans _ _ _ (wpos_eq o hx k₁ (wdom o hx s₁ k₁) k₂ (wdom o hx s₂ k₂) w _ _)
          (wpos_eq o hx k₂ (wdom o hx s₂ k₂) (K.refl s) d w _ _) r
          (rel_mono _ _ u₂ _ _ _ _ (wpos_rel S o d hx k₂ ku₂ y₂ e₂) w kw')))⟩

/-- A node of a tree that is an element is related to the node on elements at its shape and its sections of
subtrees. -/
theorem wnode_NR (e : elN (WA a a) (WB b b) (.sup x d f)) (t : K.P) (kt : K.le t s) :
    NR (WA a a) (WB b b) (.sup x d f) (wsup o x hx (wnode S o d f hx) t kt) t kt (K.refl t) :=
  Loc.unit fun u ku => ⟨rel_mono a a s hs hs x x (el_rel a hx) u (K.trans ku kt), fun w kw =>
    ⟨fun y y' ey ey' r => e.2 u _ w kw y _ ey ((o.2.2.2.2.1 _ _ _ _ _ _ _).2 (wpos_el S o d hx kt _ y' ey'))
        (rel_trans _ _ _ (wpos_eq o hx (K.refl s) d kt (wdom o hx t kt) w _ _)
          (wpos_eq o hx kt (wdom o hx t kt) (K.refl s) d w _ _) r (wpos_rel S o d hx kt _ y' ey')),
      fun y y' ey ey' r => (w_per o w).symm _ _ w _ _ (K.refl w)
        (e.2 u _ w kw _ y ((o.2.2.2.2.1 _ _ _ _ _ _ _).2 (wpos_el S o d hx kt _ y' ey')) ey
          (rel_symm _ _ (rel_trans _ _ _ (wpos_eq o hx (K.refl s) d kt (wdom o hx t kt) w _ _)
            (wpos_eq o hx kt (wdom o hx t kt) (K.refl s) d w _ _) r
            (rel_mono _ _ u _ _ _ _ (wpos_rel S o d hx kt _ y' ey') w kw))))⟩⟩

end Node

include S in
/-- A tree that is an element is, on a cover, related to a node on elements. -/
theorem w_tree_locally : ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs), elN (WA a a) (WB b b) τ →
    Loc s (fun t kt => ∃ (x : Sec.{v, u} L t (K.trans kt hs)) (hx : el a t (K.trans kt hs) x)
      (F : ∀ s' (k : K.le s' t) u (ku : K.le u s')
        (y : Sec.{v, u} (M s' (K.trans k (K.trans kt hs)) (rs x k) (wdom o hx s' k)) u ku),
        E s' (K.trans k (K.trans kt hs)) (rs x k) (wdom o hx s' k) u ku y →
        Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k (K.trans kt hs)))),
      WCoh o x hx F ∧ NR (WA a a) (WB b b) τ (wsup o x hx F t (K.refl t)) t kt (K.refl t)) := by
  intro s hs τ
  induction τ with
  | @sup s hs x d f _ =>
    intro e
    have hx : el a s hs x := (o.2.1 _ _ _).1 d
    have C := wnode_coh S o d hx e
    exact Loc.unit fun t kt => ⟨rs x kt, el_mono a hx t kt, fun s' k => wnode S o d f hx s' (K.trans k kt),
      ⟨fun s' k => C.1 s' (K.trans k kt), fun s₁ k₁ u₁ ku₁ y₁ e₁ s₂ k₂ =>
        C.2 s₁ (K.trans k₁ kt) u₁ ku₁ y₁ e₁ s₂ (K.trans k₂ kt)⟩, wnode_NR S o d hx e t kt⟩
  | @gn s hs C c ih =>
    intro e
    refine Loc.of_cover C fun u ku m => Loc.mono (fun t kt ⟨x, hx, F, hF, n⟩ => ⟨x, hx, F, hF, ?_⟩)
      (ih u ku m (e.1 u ku m))
    exact Loc.unit fun v kv m' => (w_per o v).trans _ _ _ v _ _ _ (K.refl v)
      ((w_per o v).symm _ _ v _ _ (K.refl v) (e.2 u ku v (K.trans kv kt) m m'))
      (NR_mono _ _ _ _ t _ _ n v kv)

include S in
/-- Inversion: every element of the W-type is, on a cover, related to a node on elements whose sections of subtrees
are elements and are related at related positions. -/
theorem w_locally_sup {q : K.P} {h : K.le q p} {z : Sec.{v, u} (Tr L D M E) q h}
    (hz : el (.w D a b E) q h z) :
    Loc q (fun s k => ∃ (x : Sec.{v, u} L s (K.trans k h)) (hx : el a s (K.trans k h) x)
      (F : ∀ s' (k' : K.le s' s) u (ku : K.le u s')
        (y : Sec.{v, u} (M s' (K.trans k' (K.trans k h)) (rs x k') (wdom o hx s' k')) u ku),
        E s' (K.trans k' (K.trans k h)) (rs x k') (wdom o hx s' k') u ku y →
        Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k' (K.trans k h)))),
      WCoh o x hx F ∧
        rel (.w D a b E) (.w D a b E) s (K.trans k h) (K.trans k h) (rs z k) (wsup o x hx F)) := by
  have hz' : elS (WA a a) (WB b b) q h z := hz
  refine Loc.mono (fun t kt ⟨x, hx, F, hF, n⟩ => ⟨x, hx, F, hF, ?_⟩)
    (w_tree_locally S o (z q (K.refl q)) (hz' q (K.refl q)).1)
  have hw : elS (WA a a) (WB b b) t (K.trans kt h) (wsup o x hx F) := wsup_el o x hx F hF.1 hF.2
  refine Loc.unit fun s k u ku => ⟨?_, ?_⟩
  · exact (w_per o u).trans _ _ _ u _ _ _ (K.refl u)
      ((w_per o u).trans _ _ _ u _ _ _ (K.refl u)
        (NR_mono _ _ _ _ s _ _ ((w_per o s).symm _ _ s _ _ (K.refl s) ((hz' q (K.refl q)).2 s (K.trans k kt))) u ku)
        (NR_mono _ _ _ _ t _ _ n u (K.trans ku k)))
      ((hw t (K.refl t)).2 u (K.trans ku k))
  · exact (w_per o u).trans _ _ _ u _ _ _ (K.refl u)
      ((w_per o u).trans _ _ _ u _ _ _ (K.refl u)
        ((w_per o u).symm _ _ u _ _ (K.refl u) ((hz' q (K.refl q)).2 u (K.trans ku (K.trans k kt))))
        (NR_mono _ _ _ _ t _ _ n u (K.trans ku k)))
      (NR_mono _ _ _ _ s _ _ ((hw t (K.refl t)).2 s k) u ku)

end Inv

/-! ## Induction -/

section Ind

variable (o : Ok (.w D a b E))

include o in
/-- Two elements of the W-type whose trees at the stage are related are related. -/
theorem w_rel_of_top {q : K.P} {h : K.le q p} {z z' : Sec.{v, u} (Tr L D M E) q h}
    (hz : el (.w D a b E) q h z) (hz' : el (.w D a b E) q h z')
    (n : NR (WA a a) (WB b b) (z q (K.refl q)) (z' q (K.refl q)) q (K.refl q) (K.refl q)) :
    rel (.w D a b E) (.w D a b E) q h h z z' :=
  have hz₁ : elS (WA a a) (WB b b) q h z := hz
  have hz₂ : elS (WA a a) (WB b b) q h z' := hz'
  Loc.unit fun s k u ku =>
    ⟨(w_per o u).trans _ _ _ u _ _ _ (K.refl u)
        ((w_per o u).trans _ _ _ u _ _ _ (K.refl u)
          (NR_mono _ _ _ _ s _ _ ((w_per o s).symm _ _ s _ _ (K.refl s) ((hz₁ q (K.refl q)).2 s k)) u ku)
          (NR_mono _ _ _ _ q _ _ n u (K.trans ku k)))
        ((hz₂ q (K.refl q)).2 u (K.trans ku k)),
      (w_per o u).trans _ _ _ u _ _ _ (K.refl u)
        ((w_per o u).trans _ _ _ u _ _ _ (K.refl u)
          ((w_per o u).symm _ _ u _ _ (K.refl u) ((hz₁ q (K.refl q)).2 u (K.trans ku k)))
          (NR_mono _ _ _ _ q _ _ n u (K.trans ku k)))
        (NR_mono _ _ _ _ s _ _ ((hz₂ q (K.refl q)).2 s k) u ku)⟩

variable (P : ∀ s (hs : K.le s p), Sec.{v, u} (Tr L D M E) s hs → Prop)
  (hr : ∀ s hs (z z' : Sec.{v, u} (Tr L D M E) s hs), el (.w D a b E) s hs z → el (.w D a b E) s hs z' →
    rel (.w D a b E) (.w D a b E) s hs hs z z' → P s hs z → P s hs z')
  (hl : ∀ s hs (z : Sec.{v, u} (Tr L D M E) s hs), el (.w D a b E) s hs z →
    Loc s (fun t kt => P t (K.trans kt hs) (rs z kt)) → P s hs z)
  (hn : ∀ s (hs : K.le s p) (x : Sec.{v, u} L s hs) (hx : el a s hs x)
    (F : ∀ s' (k : K.le s' s) u (ku : K.le u s')
      (y : Sec.{v, u} (M s' (K.trans k hs) (rs x k) (wdom o hx s' k)) u ku),
      E s' (K.trans k hs) (rs x k) (wdom o hx s' k) u ku y →
      Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k hs))),
    WCoh o x hx F → (∀ s' k u ku y e, P u (K.trans ku (K.trans k hs)) (F s' k u ku y e)) →
    P s hs (wsup o x hx F))

include S hr hl hn in
/-- The induction on trees: a predicate as in `Cd.w_ind` holds at every element whose tree at its stage is related
to a tree that is an element. -/
theorem w_tree_ind : ∀ {s : K.P} {hs : K.le s p} (τ : Tr L D M E s hs), elN (WA a a) (WB b b) τ →
    ∀ t (kt : K.le t s) (z : Sec.{v, u} (Tr L D M E) t (K.trans kt hs)), el (.w D a b E) t (K.trans kt hs) z →
      NR (WA a a) (WB b b) (z t (K.refl t)) τ t (K.refl t) kt → P t (K.trans kt hs) z := by
  intro s hs τ
  induction τ with
  | @sup s hs x d f ih =>
    intro e t kt z hz n
    have hx : el a s hs x := (o.2.1 _ _ _).1 d
    have C := wnode_coh S o d hx e
    have C' : WCoh o (rs x kt) (el_mono a hx t kt) (fun s' k => wnode S o d f hx s' (K.trans k kt)) :=
      ⟨fun s' k => C.1 s' (K.trans k kt), fun s₁ k₁ u₁ ku₁ y₁ e₁ s₂ k₂ =>
        C.2 s₁ (K.trans k₁ kt) u₁ ku₁ y₁ e₁ s₂ (K.trans k₂ kt)⟩
    have hw := wsup_el o (rs x kt) (el_mono a hx t kt) (fun s' k => wnode S o d f hx s' (K.trans k kt)) C'.1 C'.2
    refine hr t _ _ z hw hz (w_rel_of_top o hw hz ((w_per o t).symm _ _ t _ _ (K.refl t)
      ((w_per o t).trans _ _ _ t _ _ _ (K.refl t) n (wnode_NR S o d hx e t kt)))) ?_
    refine hn t _ (rs x kt) (el_mono a hx t kt) _ C' (fun s' k u ku y e' => ?_)
    exact ih u _ (rs (wpos S o d hx (K.trans k kt) ku y e') (K.refl u))
      ((o.2.2.2.2.1 _ _ _ _ _ _ _).2 (el_mono _ (wpos_el S o d hx (K.trans k kt) ku y e') u (K.refl u)))
      (e.1 _ _ _ _) u (K.refl u) (wsub o f (wpos S o d hx (K.trans k kt) ku y e') (wpos_el S o d hx _ ku y e'))
      (wsub_el o e _ _) ((wsub_el o e _ (wpos_el S o d hx (K.trans k kt) ku y e') u (K.refl u)).2 u (K.refl u))
  | @gn s hs C c ih =>
    intro e t kt z hz n
    have hz' : elS (WA a a) (WB b b) t (K.trans kt hs) z := hz
    refine hl t _ z hz (Loc.mono (fun v kv ⟨m⟩ => ?_) (Loc.cover C kt))
    refine ih v _ m (e.1 v _ m) v (K.refl v) (rs z kv) (el_mono (.w D a b E) hz v kv) ?_
    exact (w_per o v).trans _ _ _ v _ _ _ (K.refl v)
      ((w_per o v).symm _ _ v _ _ (K.refl v) ((hz' t (K.refl t)).2 v kv))
      ((w_per o v).trans _ _ _ v _ _ _ (K.refl v) (NR_mono _ _ _ _ t _ _ n v kv)
        ((w_per o v).symm _ _ v _ _ (K.refl v)
          (NR_gn_intro (w_per o v) _ (e.1 v _ m) C c v (K.refl v) (K.trans kv kt) (K.refl v)
            (fun u ku m' => e.2 v _ u ku m m'))))

include S hr hl hn in
/-- Induction on the W-type: a predicate on the sections of trees that respects the relation of the W-type between
elements (`hr`), is local on the elements (`hl`) and holds at every node on elements whose sections of subtrees
satisfy it (`hn`) holds at every element of the W-type.

This is the dependent elimination for the families of propositions. For a family of codes `c z` over the elements
of the W-type, coherent for the relation of the W-type, the standard derivation is: an algebra in the sum of the
family (`Cd.sigma`, with the W-type as the code of the first components) whose step pairs the node at the first
components of the results with the dependent step at the second components; `Cd.wrec` into that sum; `Cd.w_ind`
for the predicate "the first component of the recursor at `z` is related to `z`" (`Cd.wrec_rel` and `Cd.wrec_res`
give `hr` and `hl`, `Cd.wrec_sup` with `Cd.wsup_rel` gives `hn`); and the cast `Cd.coe` of the second component
along the equality of `c` at these two related elements. So `Cd.wrec` at a sum with `Cd.w_ind` gives the
dependent eliminator, and what is not in this file is the algebra in the sum: (1) the pairing and the two
projections of the sum on elements, with their elements, relations and restrictions (the relations of the
components under an equality of sums are `Cd.sigma_rel_fst`, `Cd.sigma_rel_snd`); (2) the proof of `WAlg.step_el`
and `WAlg.step_rel` for the paired step, which needs, for a step of `WAlg` at a shape `x` of a stage, the family
`F` of the node at the positions of all the restrictions of `x`, hence the cast `Cd.wpos` of the positions and its
congruence, as in `Cd.wnode_coh`; (3) the computation rule of the result, which needs that `Cd.coe` commutes with
the dependent step up to the relation. -/
theorem w_ind {s : K.P} {hs : K.le s p} (z : Sec.{v, u} (Tr L D M E) s hs) (hz : el (.w D a b E) s hs z) :
    P s hs z :=
  have hz' : elS (WA a a) (WB b b) s hs z := hz
  w_tree_ind S o P hr hl hn (z s (K.refl s)) (hz' s (K.refl s)).1 s (K.refl s) z hz
    ((hz' s (K.refl s)).2 s (K.refl s))

end Ind

/-! ## Uniqueness of the recursor among the maps -/

section Ext

variable (o : Ok (.w D a b E))
  (g : ∀ s (hs : K.le s p) (z : Sec.{v, u} (Tr L D M E) s hs), el (.w D a b E) s hs z → Sec.{v, u} N s hs)
  (g_el : ∀ s hs z hz, el c s hs (g s hs z hz))
  (g_rel : ∀ s hs z z' hz hz', rel (.w D a b E) (.w D a b E) s hs hs z z' →
    rel c c s hs hs (g s hs z hz) (g s hs z' hz'))
  (g_res : ∀ s hs z hz t (kt : K.le t s), rel c c t (K.trans kt hs) (K.trans kt hs) (rs (g s hs z hz) kt)
    (g t (K.trans kt hs) (rs z kt) (el_mono (.w D a b E) hz t kt)))
  (g_sup : ∀ s (hs : K.le s p) (x : Sec.{v, u} L s hs) (hx : el a s hs x)
    (F : ∀ s' (k : K.le s' s) u (ku : K.le u s')
      (y : Sec.{v, u} (M s' (K.trans k hs) (rs x k) (wdom o hx s' k)) u ku),
      E s' (K.trans k hs) (rs x k) (wdom o hx s' k) u ku y →
      Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k hs)))
    (C : WCoh o x hx F), rel c c s hs hs (g s hs (wsup o x hx F) (wsup_el o x hx F C.1 C.2))
      (A.step s hs x (wdom o hx s (K.refl s)) (fun u ku y e =>
        g u (K.trans ku (K.trans (K.refl s) hs)) (F s (K.refl s) u ku y e) (C.1 s (K.refl s) u ku y e))))

include g_el g_rel g_res g_sup in
/-- Uniqueness of the recursor: a map of the elements of the W-type to elements of the code that respects the
relation, commutes with restriction and satisfies the computation rule at the nodes is related to the recursor at
every element. -/
theorem wrec_ext {s : K.P} {hs : K.le s p} (z : Sec.{v, u} (Tr L D M E) s hs) (hz : el (.w D a b E) s hs z) :
    rel c c s hs hs (g s hs z hz) (wrec S oc A z hz) := by
  have tr : ∀ {t : K.P} {k : K.le t p} {y₁ y₂ y₃ : Sec.{v, u} N t k}, rel c c t k k y₁ y₂ → rel c c t k k y₂ y₃ →
      rel c c t k k y₁ y₃ :=
    fun {t k _ _ _} r r' => rel_trans c c c (ok_refl c oc t k) (ok_refl c oc t k) r r'
  refine w_ind S o (fun s hs z => ∀ hz, rel c c s hs hs (g s hs z hz) (wrec S oc A z hz)) ?_ ?_ ?_ z hz hz
  · exact fun s hs z z' hz hz' r H hz'' =>
      tr (g_rel s hs z' z hz'' hz (rel_symm _ _ r)) (tr (H hz) (wrec_rel S oc A hz hz'' r))
  · exact fun s hs z _ H hz' => rel_loc c c s hs hs _ _ (Loc.mono (fun t kt Ht =>
      tr (g_res s hs z hz' t kt) (tr (Ht _) (rel_symm c c (wrec_res S oc A hz' t kt)))) H)
  · intro s hs x hx F C IH hz'
    have RW : ∀ u (ku : K.le u s) y e u' (ku' : K.le u' s) y' e' w (kw : K.le w u) (kw' : K.le w u'),
        rel (b s hs x (wdom o hx s (K.refl s))) (b s hs x (wdom o hx s (K.refl s))) w (K.trans kw ku)
          (K.trans kw' ku') (rs y kw) (rs y' kw') →
        rel c c w (K.trans kw (K.trans ku hs)) (K.trans kw (K.trans ku hs))
          (rs (wrec S oc A (F s (K.refl s) u ku y e) (C.1 s (K.refl s) u ku y e)) kw)
          (rs (wrec S oc A (F s (K.refl s) u' ku' y' e') (C.1 s (K.refl s) u' ku' y' e')) kw') :=
      fun u ku y e u' ku' y' e' w kw kw' r =>
        tr (wrec_res S oc A (C.1 s (K.refl s) u ku y e) w kw)
          (tr (wrec_rel S oc A _ _ (C.2 s (K.refl s) u ku y e s (K.refl s) u' ku' y' e' w kw kw' r))
            (rel_symm c c (wrec_res S oc A (C.1 s (K.refl s) u' ku' y' e') w kw')))
    have RG : ∀ u (ku : K.le u s) y e u' (ku' : K.le u' s) y' e' w (kw : K.le w u) (kw' : K.le w u'),
        rel (b s hs x (wdom o hx s (K.refl s))) (b s hs x (wdom o hx s (K.refl s))) w (K.trans kw ku)
          (K.trans kw' ku') (rs y kw) (rs y' kw') →
        rel c c w (K.trans kw (K.trans ku hs)) (K.trans kw (K.trans ku hs))
          (rs (g u (K.trans ku (K.trans (K.refl s) hs)) (F s (K.refl s) u ku y e) (C.1 s (K.refl s) u ku y e)) kw)
          (rs (g u' (K.trans ku' (K.trans (K.refl s) hs)) (F s (K.refl s) u' ku' y' e')
            (C.1 s (K.refl s) u' ku' y' e')) kw') :=
      fun u ku y e u' ku' y' e' w kw kw' r =>
        tr (g_res _ _ _ (C.1 s (K.refl s) u ku y e) w kw)
          (tr (g_rel _ _ _ _ _ _ (C.2 s (K.refl s) u ku y e s (K.refl s) u' ku' y' e' w kw kw' r))
            (rel_symm c c (g_res _ _ _ (C.1 s (K.refl s) u' ku' y' e') w kw')))
    have RM : ∀ u (ku : K.le u s) y e u' (ku' : K.le u' s) y' e' w (kw : K.le w u) (kw' : K.le w u'),
        rel (b s hs x (wdom o hx s (K.refl s))) (b s hs x (wdom o hx s (K.refl s))) w (K.trans kw ku)
          (K.trans kw' ku') (rs y kw) (rs y' kw') →
        rel c c w (K.trans kw (K.trans ku hs)) (K.trans kw (K.trans ku hs))
          (rs (g u (K.trans ku (K.trans (K.refl s) hs)) (F s (K.refl s) u ku y e) (C.1 s (K.refl s) u ku y e)) kw)
          (rs (wrec S oc A (F s (K.refl s) u' ku' y' e') (C.1 s (K.refl s) u' ku' y' e')) kw') :=
      fun u ku y e u' ku' y' e' w kw kw' r =>
        tr (RG u ku y e u' ku' y' e' w kw kw' r)
          (rel_mono c c u' _ _ _ _ (IH s (K.refl s) u' ku' y' e' (C.1 s (K.refl s) u' ku' y' e')) w kw')
    refine tr (g_sup s hs x hx F C) (tr ?_ (rel_symm c c (wrec_sup S oc A o x hx F C.1 C.2)))
    exact A.step_rel s hs x (wdom o hx s (K.refl s)) _ s hs x (wdom o hx s (K.refl s)) _ s (K.refl s) (K.refl s)
      ⟨fun u ku y e => g_el _ _ _ _, fun u ku w kw y y' e e' r => RG u ku y e w _ y' e' w kw (K.refl w) r⟩
      ⟨fun u ku y e => wrec_el S oc A _, fun u ku w kw y y' e e' r => RW u ku y e w _ y' e' w kw (K.refl w) r⟩
      (fun u ku => rel_mono a a s hs hs x x (el_rel a hx) u (K.trans ku (K.refl s)))
      (fun u ku w kw =>
        ⟨fun y y' e e' r => RM u _ y e w _ y' e' w kw (K.refl w) r,
          fun y y' e e' r => RM w _ y e u _ y' e' w (K.refl w) kw r⟩)

end Ext

end Cd

end Sheaf.Glue
