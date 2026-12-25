/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.SigmaOps
import Sheaf.Glue.WRec

/-!
# The universe of sheaves with gluing: the dependent eliminator of the W-type

Let `w D a b E` be a W-type of the universe and `c` a family of codes over its elements, coherent for the relation
of the W-type, so that the sum `sigma DW (w D a b E) c` is a code of the universe. This file has the eliminator of
the W-type with the motive `c`.

* `Cd.WDGood`, `Cd.WDAlg`: a dependent algebra. The step takes a node on elements (`Cd.wsup`) and, for every
  position of a restriction of the shape, an element of the motive at the section of subtrees (the induction
  hypotheses); its value is an element of the motive at the node (`step_el`), it respects the relations
  (`step_rel`) and commutes with restriction (`step_res`).
* `Cd.welim`: the eliminator, with `Cd.welim_el`, `Cd.welim_rel`, `Cd.welim_rel_res`, `Cd.welim_res` and the
  computation rule `Cd.welim_sup`.

The construction is the fold of the trees (`Sheaf/Glue/TreeFold.lean`) into the sum of the motive: the step pairs
the node at the first projections of the results with the dependent step at the second projections (`Cd.pstep`).
The first projection of the fold at `z` is related to `z` (`Cd.wpair_fst`, by `Cd.w_ind`), and the eliminator is the
cast of the second projection along the coherence of the motive.

The step of an algebra of the fold is a function of raw families of results, but the pair needs a proof that the
node at the first projections is an element, and this holds only for the good families. So the fold is not taken
into the sum itself but into the partial elements of the sum (`LE.Target.partT`): a partial element has a
proposition, its domain, and a value for every proof of it. The domain of the step at a family is the proposition
that the family is good. The elements of the target are the partial elements that are defined everywhere and whose
value is an element, so the fold at an element is defined (`Cd.wpair`).
-/

set_option autoImplicit false

universe v u w

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K]

/-! ## Partial elements of a target -/

/-- A partial value: a proposition, the domain, and a value for every proof of it. -/
structure PVal (α : Type w) : Type w where
  /-- The domain. -/
  dom : Prop
  /-- The value. -/
  val : dom → α

namespace LE.Target

variable {p : K.P} {N : ∀ q, K.le q p → Type (max v u)}

/-- A section of partial values is defined at every stage. -/
def PDef {q : K.P} {h : K.le q p} (y : Sec.{v, u} (fun q h => PVal (N q h)) q h) : Prop :=
  ∀ s (k : K.le s q), (y s k).dom

/-- The section of the values of a section of partial values that is defined at every stage. -/
def ptot {q : K.P} {h : K.le q p} (y : Sec.{v, u} (fun q h => PVal (N q h)) q h) (hd : PDef y) :
    Sec.{v, u} N q h :=
  fun s k => (y s k).val (hd s k)

variable (T : LE.Target.{v, u} N)

/-- Two sections of partial values that are, on a cover, defined with related values, and that are defined, have
related values. -/
theorem ptot_r {t : K.P} {k : K.le t p} {y y' : Sec.{v, u} (fun q h => PVal (N q h)) t k}
    (H : Loc t (fun u ku => ∃ (hd : PDef (rs y ku)) (hd' : PDef (rs y' ku)),
      T.r u (K.trans ku k) (ptot (rs y ku) hd) (ptot (rs y' ku) hd')))
    (hd : PDef y) (hd' : PDef y') : T.r t k (ptot y hd) (ptot y' hd') :=
  T.r_loc (Loc.mono (fun _ _ ⟨_, _, r⟩ => r) H)

/-- Two sections of partial values that are defined, with related values, are related on a cover. -/
theorem ptot_r_intro {t : K.P} {k : K.le t p} {y y' : Sec.{v, u} (fun q h => PVal (N q h)) t k}
    (hd : PDef y) (hd' : PDef y') (r : T.r t k (ptot y hd) (ptot y' hd')) :
    Loc t (fun u ku => ∃ (hd : PDef (rs y ku)) (hd' : PDef (rs y' ku)),
      T.r u (K.trans ku k) (ptot (rs y ku) hd) (ptot (rs y' ku) hd')) :=
  Loc.unit fun u ku => ⟨fun w kw => hd w (K.trans kw ku), fun w kw => hd' w (K.trans kw ku), T.r_mono r u ku⟩

/-- A section of partial values that is defined with a value that is an element is defined. -/
theorem pel_dom {t : K.P} {k : K.le t p} {y : Sec.{v, u} (fun q h => PVal (N q h)) t k}
    (he : ∃ hd : PDef y, T.el t k (ptot y hd)) : PDef y :=
  he.elim fun hd _ => hd

/-- The value of a section of partial values that is defined with a value that is an element is an element. -/
theorem pel_el {t : K.P} {k : K.le t p} {y : Sec.{v, u} (fun q h => PVal (N q h)) t k}
    (he : ∃ hd : PDef y, T.el t k (ptot y hd)) : T.el t k (ptot y (pel_dom T he)) :=
  he.elim fun _ e => e

/-- The target of the partial elements of a target. An element is a section of partial values that is defined at
every stage and whose value is an element; two sections are related when, on a cover, they are defined and their
values are related. The amalgamation is the amalgamation of the values, defined everywhere. -/
def partT : LE.Target.{v, u} (fun q h => PVal (N q h)) where
  el := fun t k y => ∃ hd : PDef y, T.el t k (ptot y hd)
  r := fun t k y y' => Loc t (fun u ku => ∃ (hd : PDef (rs y ku)) (hd' : PDef (rs y' ku)),
    T.r u (K.trans ku k) (ptot (rs y ku) hd) (ptot (rs y' ku) hd'))
  r_mono := fun H u ku => Loc.res H u ku
  r_loc := fun H => Loc.join H
  r_symm := fun H => Loc.mono (fun _ _ ⟨hd, hd', r⟩ => ⟨hd', hd, T.r_symm r⟩) H
  r_trans := fun H H' => Loc.mono (fun _ _ ⟨⟨hd, _, r⟩, ⟨_, hd', r'⟩⟩ => ⟨hd, hd', T.r_trans r r'⟩) (Loc.and H H')
  gl := fun q h V g he hc s k => ⟨True, fun _ =>
    T.gl q h V (fun s k m => ptot (g s k m) (pel_dom T (he s k m))) (fun s k m => pel_el T (he s k m))
      (fun s k m t kt m' => ptot_r T (hc s k m t kt m') (fun w kw => pel_dom T (he s k m) w (K.trans kw kt))
        (pel_dom T (he t (K.trans kt k) m'))) s k⟩
  gl_el := fun q h V _ _ _ => ⟨fun _ _ => trivial, T.gl_el q h V _ _ _⟩
  gl_spec := fun q h V g he hc s k m => Loc.unit fun u ku =>
    ⟨fun w kw => pel_dom T (he s k m) w (K.trans kw ku), fun _ _ => trivial,
      T.r_mono (T.gl_spec q h V (fun s k m => ptot (g s k m) (pel_dom T (he s k m)))
        (fun s k m => pel_el T (he s k m))
        (fun s k m t kt m' => ptot_r T (hc s k m t kt m') (fun w kw => pel_dom T (he s k m) w (K.trans kw kt))
          (pel_dom T (he t (K.trans kt k) m'))) s k m) u ku⟩

end LE.Target

variable {Bs : Base.{v, u} K} [Base.Strict Bs]

namespace Cd

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {E : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x) s (k : K.le s q),
    Sec.{v, u} (M q h x d) s k → Prop}
  {a : Cd Bs p L} {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}
  {DW : ∀ q (h : K.le q p), Sec.{v, u} (Tr L D M E) q h → Prop}
  {N : ∀ q (h : K.le q p) (z : Sec.{v, u} (Tr L D M E) q h), DW q h z → ∀ s, K.le s q → Type (max v u)}
  {c : ∀ q (h : K.le q p) (z : Sec.{v, u} (Tr L D M E) q h) (dz : DW q h z), Cd Bs q (N q h z dz)}

/-! ## Dependent algebras -/

/-- The families of sections of subtrees of a node on elements with the shape `x`: a section of trees for every
position of a restriction of `x` at a later stage (the argument of `Cd.wsup`). -/
abbrev WFam (o : Ok (.w D a b E)) {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) :
    Type (max v u) :=
  ∀ s' (k : K.le s' s) u (ku : K.le u s') (y : Sec.{v, u} (M s' (K.trans k hs) (rs x k) (wdom o hx s' k)) u ku),
    E s' (K.trans k hs) (rs x k) (wdom o hx s' k) u ku y → Sec.{v, u} (Tr L D M E) u (K.trans ku (K.trans k hs))

/-- The families of induction hypotheses of a node on elements: for every position of a restriction of the shape,
a raw element, at the stage of the position, of the motive at the section of subtrees. -/
abbrev WHyp (os : Ok (.sigma DW (.w D a b E) c)) {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs)
    (hx : el a s hs x) (F : WFam os.1 x hx) (C : WCoh os.1 x hx F) : Type (max v u) :=
  ∀ s' (k : K.le s' s) u (ku : K.le u s') (y : Sec.{v, u} (M s' (K.trans k hs) (rs x k) (wdom os.1 hx s' k)) u ku)
    (e : E s' (K.trans k hs) (rs x k) (wdom os.1 hx s' k) u ku y),
    Sec.{v, u} (N u (K.trans ku (K.trans k hs)) (F s' k u ku y e) (sdom os (C.1 s' k u ku y e))) u (K.refl u)

/-- The hypotheses of a node restrict to a later stage. -/
theorem WCoh.res {o : Ok (.w D a b E)} {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} {hx : el a s hs x}
    {F : WFam o x hx} (C : WCoh o x hx F) {t : K.P} (kt : K.le t s) :
    WCoh o (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) :=
  ⟨fun s' k => C.1 s' (K.trans k kt), fun s₁ k₁ u₁ ku₁ y₁ e₁ s₂ k₂ =>
    C.2 s₁ (K.trans k₁ kt) u₁ ku₁ y₁ e₁ s₂ (K.trans k₂ kt)⟩

/-- A family of induction hypotheses is good: the hypotheses are elements of the motive at the sections of
subtrees, and the hypotheses at two related positions are related, between the codes of the motive at the two
sections of subtrees. -/
def WDGood (os : Ok (.sigma DW (.w D a b E) c)) {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs)
    (hx : el a s hs x) (F : WFam os.1 x hx) (C : WCoh os.1 x hx F) (ψ : WHyp os x hx F C) : Prop :=
  (∀ s' k u ku y e, el (c u (K.trans ku (K.trans k hs)) (F s' k u ku y e) (sdom os (C.1 s' k u ku y e))) u
    (K.refl u) (ψ s' k u ku y e)) ∧
  ∀ s₁ (k₁ : K.le s₁ s) u (ku : K.le u s₁) y e s₂ (k₂ : K.le s₂ s) u' (ku' : K.le u' s₂) y' e' w
      (kw : K.le w u) (kw' : K.le w u'),
    rel (b s₁ (K.trans k₁ hs) (rs x k₁) (wdom os.1 hx s₁ k₁)) (b s₂ (K.trans k₂ hs) (rs x k₂) (wdom os.1 hx s₂ k₂))
      w (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw') →
    rel (c u (K.trans ku (K.trans k₁ hs)) (F s₁ k₁ u ku y e) (sdom os (C.1 s₁ k₁ u ku y e)))
      (c u' (K.trans ku' (K.trans k₂ hs)) (F s₂ k₂ u' ku' y' e') (sdom os (C.1 s₂ k₂ u' ku' y' e'))) w kw kw'
      (rs (ψ s₁ k₁ u ku y e) kw) (rs (ψ s₂ k₂ u' ku' y' e') kw')

/-- A good family of induction hypotheses restricts to a later stage. -/
theorem WDGood.res {os : Ok (.sigma DW (.w D a b E) c)} {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs}
    {hx : el a s hs x} {F : WFam os.1 x hx} {C : WCoh os.1 x hx F} {ψ : WHyp os x hx F C}
    (g : WDGood os x hx F C ψ) {t : K.P} (kt : K.le t s) :
    WDGood os (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) (C.res kt)
      (fun s' k => ψ s' (K.trans k kt)) :=
  ⟨fun s' k => g.1 s' (K.trans k kt), fun s₁ k₁ u₁ ku₁ y₁ e₁ s₂ k₂ =>
    g.2 s₁ (K.trans k₁ kt) u₁ ku₁ y₁ e₁ s₂ (K.trans k₂ kt)⟩

/-- A dependent algebra for the W-type `w D a b E` in the family of codes `c` over its elements. The step takes a
node on elements, that is a shape `x`, a family `F` of sections of subtrees with the hypotheses of the node, and a
family of induction hypotheses: a raw element of the motive at every section of subtrees. -/
structure WDAlg (os : Ok (.sigma DW (.w D a b E) c)) where
  /-- The step: a raw element of the motive at the node. -/
  step : ∀ s (hs : K.le s p) (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam os.1 x hx)
    (C : WCoh os.1 x hx F), WHyp os x hx F C →
    Sec.{v, u} (N s hs (wsup os.1 x hx F) (sdom os (wsup_el os.1 x hx F C.1 C.2))) s (K.refl s)
  /-- The step at a good family of induction hypotheses is an element of the motive at the node. -/
  step_el : ∀ s hs x hx F C ψ, WDGood os x hx F C ψ →
    el (c s hs (wsup os.1 x hx F) (sdom os (wsup_el os.1 x hx F C.1 C.2))) s (K.refl s) (step s hs x hx F C ψ)
  /-- The steps at two nodes are related, between the codes of the motive at the two nodes, when the shapes are
  related and, at related positions, the sections of subtrees are related and the induction hypotheses are
  related. -/
  step_rel : ∀ s hs x hx F C ψ x' hx' F' C' ψ', WDGood os x hx F C ψ → WDGood os x' hx' F' C' ψ' →
    rel a a s hs hs x x' →
    (∀ s₁ (k₁ : K.le s₁ s) u (ku : K.le u s₁) y e s₂ (k₂ : K.le s₂ s) u' (ku' : K.le u' s₂) y' e' w
        (kw : K.le w u) (kw' : K.le w u'),
      rel (b s₁ (K.trans k₁ hs) (rs x k₁) (wdom os.1 hx s₁ k₁))
        (b s₂ (K.trans k₂ hs) (rs x' k₂) (wdom os.1 hx' s₂ k₂)) w (K.trans kw ku) (K.trans kw' ku') (rs y kw)
        (rs y' kw') →
      rel (.w D a b E) (.w D a b E) w (K.trans kw (K.trans ku (K.trans k₁ hs)))
        (K.trans kw' (K.trans ku' (K.trans k₂ hs))) (rs (F s₁ k₁ u ku y e) kw) (rs (F' s₂ k₂ u' ku' y' e') kw') ∧
      rel (c u (K.trans ku (K.trans k₁ hs)) (F s₁ k₁ u ku y e) (sdom os (C.1 s₁ k₁ u ku y e)))
        (c u' (K.trans ku' (K.trans k₂ hs)) (F' s₂ k₂ u' ku' y' e') (sdom os (C'.1 s₂ k₂ u' ku' y' e'))) w kw kw'
        (rs (ψ s₁ k₁ u ku y e) kw) (rs (ψ' s₂ k₂ u' ku' y' e') kw')) →
    rel (c s hs (wsup os.1 x hx F) (sdom os (wsup_el os.1 x hx F C.1 C.2)))
      (c s hs (wsup os.1 x' hx' F') (sdom os (wsup_el os.1 x' hx' F' C'.1 C'.2))) s (K.refl s) (K.refl s)
      (step s hs x hx F C ψ) (step s hs x' hx' F' C' ψ')
  /-- The restriction of the step is related to the step at the restrictions, between the codes of the motive at
  the node and at its restriction. -/
  step_res : ∀ s hs x hx F C ψ, WDGood os x hx F C ψ → ∀ t (kt : K.le t s),
    rel (c s hs (wsup os.1 x hx F) (sdom os (wsup_el os.1 x hx F C.1 C.2)))
      (c t (K.trans kt hs) (wsup os.1 (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)))
        (sdom os (wsup_el os.1 (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) (C.res kt).1
          (C.res kt).2))) t kt (K.refl t)
      (rs (step s hs x hx F C ψ) kt)
      (step t (K.trans kt hs) (rs x kt) (el_mono a hx t kt) (fun s' k => F s' (K.trans k kt)) (C.res kt)
        (fun s' k => ψ s' (K.trans k kt)))

/-! ## The paired step -/

section Step

variable (S : Base.Amalg Bs) (os : Ok (.sigma DW (.w D a b E) c))

include os in
/-- A shape of the domain is an element of the code of shapes. -/
theorem wshape {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} (d : D s hs x) : el a s hs x :=
  (os.1.2.1 s hs x).1 d

include os in
/-- An element of the code of positions is a position. -/
theorem wposE {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} {d : D s hs x} {u : K.P} {ku : K.le u s}
    {y : Sec.{v, u} (M s hs x d) u ku} (ey : el (b s hs x d) u ku y) : E s hs x d u ku y :=
  (os.1.2.2.2.2.1 _ _ _ _ _ _ _).2 ey

include os in
/-- A position is an element of the code of positions. -/
theorem wposEl {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} {d : D s hs x} {u : K.P} {ku : K.le u s}
    {y : Sec.{v, u} (M s hs x d) u ku} (e : E s hs x d u ku y) : el (b s hs x d) u ku y :=
  (os.1.2.2.2.2.1 _ _ _ _ _ _ _).1 e

/-- The casts (`Cd.wpos`) of two related positions of restrictions of two shapes, related at a stage `t`, to
positions of the shapes are related. -/
theorem wpos_rel₂ {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} (d : D s hs x) {s' : K.P} {hs' : K.le s' p}
    {x' : Sec.{v, u} L s' hs'} (d' : D s' hs' x') {t : K.P} (kt : K.le t s) (kt' : K.le t s')
    (r : rel a a t (K.trans kt hs) (K.trans kt' hs') (rs x kt) (rs x' kt'))
    {s₁ : K.P} (k₁ : K.le s₁ t) {u : K.P} (ku : K.le u s₁)
    (y : Sec.{v, u} (M s₁ (K.trans (K.trans k₁ kt) hs) (rs x (K.trans k₁ kt))
      (wdom os.1 (wshape os d) s₁ (K.trans k₁ kt))) u ku)
    (e : E s₁ (K.trans (K.trans k₁ kt) hs) (rs x (K.trans k₁ kt)) (wdom os.1 (wshape os d) s₁ (K.trans k₁ kt)) u ku y)
    {s₂ : K.P} (k₂ : K.le s₂ t) {u' : K.P} (ku' : K.le u' s₂)
    (y' : Sec.{v, u} (M s₂ (K.trans (K.trans k₂ kt') hs') (rs x' (K.trans k₂ kt'))
      (wdom os.1 (wshape os d') s₂ (K.trans k₂ kt'))) u' ku')
    (e' : E s₂ (K.trans (K.trans k₂ kt') hs') (rs x' (K.trans k₂ kt'))
      (wdom os.1 (wshape os d') s₂ (K.trans k₂ kt')) u' ku' y')
    {w : K.P} (kw : K.le w u) (kw' : K.le w u')
    (rr : rel (b s₁ (K.trans (K.trans k₁ kt) hs) (rs x (K.trans k₁ kt)) (wdom os.1 (wshape os d) s₁ (K.trans k₁ kt)))
      (b s₂ (K.trans (K.trans k₂ kt') hs') (rs x' (K.trans k₂ kt')) (wdom os.1 (wshape os d') s₂ (K.trans k₂ kt')))
      w (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw')) :
    rel (b s hs x d) (b s' hs' x' d') w (K.trans kw (K.trans ku (K.trans k₁ kt)))
      (K.trans kw' (K.trans ku' (K.trans k₂ kt')))
      (rs (wpos S os.1 d (wshape os d) (K.trans k₁ kt) ku y e) kw)
      (rs (wpos S os.1 d' (wshape os d') (K.trans k₂ kt') ku' y' e') kw') := by
  have ra₁ : rel a a w (K.trans (K.trans kw (K.trans ku (K.trans k₁ kt))) hs)
      (K.trans (K.trans kw ku) (K.trans (K.trans k₁ kt) hs)) (rs x (K.trans kw (K.trans ku (K.trans k₁ kt))))
      (rs (rs x (K.trans k₁ kt)) (K.trans kw ku)) :=
    rel_mono a a s hs hs x x (el_rel a (wshape os d)) w (K.trans kw (K.trans ku (K.trans k₁ kt)))
  have ra₂ : rel a a w (K.trans (K.trans kw ku) (K.trans (K.trans k₁ kt) hs))
      (K.trans (K.trans kw' ku') (K.trans (K.trans k₂ kt') hs')) (rs (rs x (K.trans k₁ kt)) (K.trans kw ku))
      (rs (rs x' (K.trans k₂ kt')) (K.trans kw' ku')) :=
    rel_mono a a t _ _ _ _ r w (K.trans (K.trans kw ku) k₁)
  have ra₃ : rel a a w (K.trans (K.trans kw' ku') (K.trans (K.trans k₂ kt') hs'))
      (K.trans (K.trans kw' (K.trans ku' (K.trans k₂ kt'))) hs') (rs (rs x' (K.trans k₂ kt')) (K.trans kw' ku'))
      (rs x' (K.trans kw' (K.trans ku' (K.trans k₂ kt')))) :=
    rel_mono a a s' hs' hs' x' x' (el_rel a (wshape os d')) w (K.trans kw' (K.trans ku' (K.trans k₂ kt')))
  exact coh_trans os.1.2.1 os.1.2.2.2.1
    (rel_symm _ _ (rel_mono _ _ u _ _ _ _ (wpos_rel S os.1 d (wshape os d) (K.trans k₁ kt) ku y e) w kw))
    (coh_trans os.1.2.1 os.1.2.2.2.1 rr
      (rel_mono _ _ u' _ _ _ _ (wpos_rel S os.1 d' (wshape os d') (K.trans k₂ kt') ku' y' e') w kw') ra₂ ra₃)
    ra₁ (rel_trans_self os.1.1 ra₂ ra₃)

/-- The results of two families at two shapes are related at related positions, below a stage `t`: the form of
the hypothesis of `WAlg.step_rel` with the two positions at two stages. -/
def WRel₂ (a : Cd Bs p L) (b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d))
    (c : ∀ q (h : K.le q p) (z : Sec.{v, u} (Tr L D M E) q h) (dz : DW q h z), Cd Bs q (N q h z dz))
    {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} (d : D s hs x)
    (φ : ∀ u (ku : K.le u s) (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y →
      Sec.{v, u} (SgL DW N) u (K.trans ku hs))
    {s' : K.P} {hs' : K.le s' p} {x' : Sec.{v, u} L s' hs'} (d' : D s' hs' x')
    (φ' : ∀ u (ku : K.le u s') (y : Sec.{v, u} (M s' hs' x' d') u ku), E s' hs' x' d' u ku y →
      Sec.{v, u} (SgL DW N) u (K.trans ku hs'))
    {t : K.P} (kt : K.le t s) (kt' : K.le t s') : Prop :=
  ∀ u (ku : K.le u t) (y : Sec.{v, u} (M s hs x d) u (K.trans ku kt)) (e : E s hs x d u (K.trans ku kt) y) u'
    (ku' : K.le u' t) (y' : Sec.{v, u} (M s' hs' x' d') u' (K.trans ku' kt'))
    (e' : E s' hs' x' d' u' (K.trans ku' kt') y') w (kw : K.le w u) (kw' : K.le w u'),
    rel (b s hs x d) (b s' hs' x' d') w (K.trans kw (K.trans ku kt)) (K.trans kw' (K.trans ku' kt')) (rs y kw)
      (rs y' kw') →
    rel (.sigma DW (.w D a b E) c) (.sigma DW (.w D a b E) c) w (K.trans kw (K.trans (K.trans ku kt) hs))
      (K.trans kw' (K.trans (K.trans ku' kt') hs')) (rs (φ u (K.trans ku kt) y e) kw)
      (rs (φ' u' (K.trans ku' kt') y' e') kw')

section One

variable {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} (d : D s hs x)
  (φ : ∀ u (ku : K.le u s) (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y →
    Sec.{v, u} (SgL DW N) u (K.trans ku hs))

/-- The sections of subtrees of the paired step: at a position of a restriction of the shape, the first projection
of the result at the cast of the position. -/
def pF : WFam os.1 x (wshape os d) := fun _ k u ku y e =>
  sfst (φ u (K.trans ku k) (wpos S os.1 d (wshape os d) k ku y e)
    (wposE os (wpos_el S os.1 d (wshape os d) k ku y e)))

include os in
/-- A good family of results is related to itself at related positions at two stages. -/
theorem wgood_two (G : WGood (E := E) b (.sigma DW (.w D a b E) c) x d φ) :
    WRel₂ a b c d φ d φ (K.refl s) (K.refl s) :=
  fun u ku y e u' ku' y' e' w kw kw' rr =>
    rel_trans_self os
      (G.2 u (K.trans ku (K.refl s)) w kw y (rs y' kw') e (wposE os (el_mono _ (wposEl os e') w kw')) rr)
      (rel_symm _ _ (G.2 u' (K.trans ku' (K.refl s)) w kw' y' (rs y' kw') e'
        (wposE os (el_mono _ (wposEl os e') w kw')) (el_rel _ (el_mono _ (wposEl os e') w kw'))))

end One

section Two

variable {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} (d : D s hs x)
  (φ : ∀ u (ku : K.le u s) (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y →
    Sec.{v, u} (SgL DW N) u (K.trans ku hs))
  {s' : K.P} {hs' : K.le s' p} {x' : Sec.{v, u} L s' hs'} (d' : D s' hs' x')
  (φ' : ∀ u (ku : K.le u s') (y : Sec.{v, u} (M s' hs' x' d') u ku), E s' hs' x' d' u ku y →
    Sec.{v, u} (SgL DW N) u (K.trans ku hs'))
  (G : WGood (E := E) b (.sigma DW (.w D a b E) c) x d φ)
  (G' : WGood (E := E) b (.sigma DW (.w D a b E) c) x' d' φ')
  {t : K.P} (kt : K.le t s) (kt' : K.le t s') (H : WRel₂ a b c d φ d' φ' kt kt')
  (r : rel a a t (K.trans kt hs) (K.trans kt' hs') (rs x kt) (rs x' kt'))
  {s₁ : K.P} (k₁ : K.le s₁ t) {u : K.P} (ku : K.le u s₁)
  (y : Sec.{v, u} (M s₁ (K.trans (K.trans k₁ kt) hs) (rs x (K.trans k₁ kt))
    (wdom os.1 (wshape os d) s₁ (K.trans k₁ kt))) u ku)
  (e : E s₁ (K.trans (K.trans k₁ kt) hs) (rs x (K.trans k₁ kt)) (wdom os.1 (wshape os d) s₁ (K.trans k₁ kt)) u ku y)
  {s₂ : K.P} (k₂ : K.le s₂ t) {u' : K.P} (ku' : K.le u' s₂)
  (y' : Sec.{v, u} (M s₂ (K.trans (K.trans k₂ kt') hs') (rs x' (K.trans k₂ kt'))
    (wdom os.1 (wshape os d') s₂ (K.trans k₂ kt'))) u' ku')
  (e' : E s₂ (K.trans (K.trans k₂ kt') hs') (rs x' (K.trans k₂ kt'))
    (wdom os.1 (wshape os d') s₂ (K.trans k₂ kt')) u' ku' y')
  {w : K.P} (kw : K.le w u) (kw' : K.le w u')
  (rr : rel (b s₁ (K.trans (K.trans k₁ kt) hs) (rs x (K.trans k₁ kt)) (wdom os.1 (wshape os d) s₁ (K.trans k₁ kt)))
    (b s₂ (K.trans (K.trans k₂ kt') hs') (rs x' (K.trans k₂ kt')) (wdom os.1 (wshape os d') s₂ (K.trans k₂ kt')))
    w (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw'))

include H r rr in
/-- The results of two related families at the casts of two related positions of restrictions of the shapes are
related. -/
theorem pcore :
    rel (.sigma DW (.w D a b E) c) (.sigma DW (.w D a b E) c) w
      (K.trans kw (K.trans (K.trans ku (K.trans k₁ kt)) hs)) (K.trans kw' (K.trans (K.trans ku' (K.trans k₂ kt')) hs'))
      (rs (φ u (K.trans ku (K.trans k₁ kt)) (wpos S os.1 d (wshape os d) (K.trans k₁ kt) ku y e)
        (wposE os (wpos_el S os.1 d (wshape os d) (K.trans k₁ kt) ku y e))) kw)
      (rs (φ' u' (K.trans ku' (K.trans k₂ kt')) (wpos S os.1 d' (wshape os d') (K.trans k₂ kt') ku' y' e')
        (wposE os (wpos_el S os.1 d' (wshape os d') (K.trans k₂ kt') ku' y' e'))) kw') :=
  H u (K.trans ku k₁) (wpos S os.1 d (wshape os d) (K.trans k₁ kt) ku y e)
    (wposE os (wpos_el S os.1 d (wshape os d) (K.trans k₁ kt) ku y e)) u' (K.trans ku' k₂)
    (wpos S os.1 d' (wshape os d') (K.trans k₂ kt') ku' y' e')
    (wposE os (wpos_el S os.1 d' (wshape os d') (K.trans k₂ kt') ku' y' e')) w kw kw'
    (wpos_rel₂ S os d d' kt kt' r k₁ ku y e k₂ ku' y' e' kw kw' rr)

include G G' H r rr in
/-- The sections of subtrees of the paired steps at two related families are related at related positions. -/
theorem pF_rel :
    rel (.w D a b E) (.w D a b E) w (K.trans kw (K.trans ku (K.trans (K.trans k₁ kt) hs)))
      (K.trans kw' (K.trans ku' (K.trans (K.trans k₂ kt') hs')))
      (rs (pF S os d φ s₁ (K.trans k₁ kt) u ku y e) kw) (rs (pF S os d' φ' s₂ (K.trans k₂ kt') u' ku' y' e') kw') :=
  sfst_rel_res os (G.1 _ _ _ _) (G'.1 _ _ _ _)
    (pcore S os d φ d' φ' kt kt' H r k₁ ku y e k₂ ku' y' e' kw kw' rr)

end Two

section One

variable {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} (d : D s hs x)
  (φ : ∀ u (ku : K.le u s) (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y →
    Sec.{v, u} (SgL DW N) u (K.trans ku hs))
  (G : WGood (E := E) b (.sigma DW (.w D a b E) c) x d φ)

include G in
/-- The sections of subtrees of the paired step at a good family satisfy the hypotheses of the node. -/
theorem pC : WCoh os.1 x (wshape os d) (pF S os d φ) :=
  ⟨fun _ _ _ _ _ _ => sfst_el os _, fun _ k₁ _ ku y e _ k₂ _ ku' y' e' _ kw kw' rr =>
    pF_rel S os d φ d φ G G (K.refl s) (K.refl s) (wgood_two os d φ G) (el_rel a (wshape os d)) k₁ ku y e k₂ ku'
      y' e' kw kw' rr⟩

/-- The induction hypotheses of the paired step: at a position of a restriction of the shape, the second
projection of the result at the cast of the position. -/
def pψ : WHyp os x (wshape os d) (pF S os d φ) (pC S os d φ G) := fun _ k u ku y e =>
  ssnd (φ u (K.trans ku k) (wpos S os.1 d (wshape os d) k ku y e)
    (wposE os (wpos_el S os.1 d (wshape os d) k ku y e)))

end One

section Two

variable {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} (d : D s hs x)
  (φ : ∀ u (ku : K.le u s) (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y →
    Sec.{v, u} (SgL DW N) u (K.trans ku hs))
  {s' : K.P} {hs' : K.le s' p} {x' : Sec.{v, u} L s' hs'} (d' : D s' hs' x')
  (φ' : ∀ u (ku : K.le u s') (y : Sec.{v, u} (M s' hs' x' d') u ku), E s' hs' x' d' u ku y →
    Sec.{v, u} (SgL DW N) u (K.trans ku hs'))
  (G : WGood (E := E) b (.sigma DW (.w D a b E) c) x d φ)
  (G' : WGood (E := E) b (.sigma DW (.w D a b E) c) x' d' φ')
  {t : K.P} (kt : K.le t s) (kt' : K.le t s') (H : WRel₂ a b c d φ d' φ' kt kt')
  (r : rel a a t (K.trans kt hs) (K.trans kt' hs') (rs x kt) (rs x' kt'))
  {s₁ : K.P} (k₁ : K.le s₁ t) {u : K.P} (ku : K.le u s₁)
  (y : Sec.{v, u} (M s₁ (K.trans (K.trans k₁ kt) hs) (rs x (K.trans k₁ kt))
    (wdom os.1 (wshape os d) s₁ (K.trans k₁ kt))) u ku)
  (e : E s₁ (K.trans (K.trans k₁ kt) hs) (rs x (K.trans k₁ kt)) (wdom os.1 (wshape os d) s₁ (K.trans k₁ kt)) u ku y)
  {s₂ : K.P} (k₂ : K.le s₂ t) {u' : K.P} (ku' : K.le u' s₂)
  (y' : Sec.{v, u} (M s₂ (K.trans (K.trans k₂ kt') hs') (rs x' (K.trans k₂ kt'))
    (wdom os.1 (wshape os d') s₂ (K.trans k₂ kt'))) u' ku')
  (e' : E s₂ (K.trans (K.trans k₂ kt') hs') (rs x' (K.trans k₂ kt'))
    (wdom os.1 (wshape os d') s₂ (K.trans k₂ kt')) u' ku' y')
  {w : K.P} (kw : K.le w u) (kw' : K.le w u')
  (rr : rel (b s₁ (K.trans (K.trans k₁ kt) hs) (rs x (K.trans k₁ kt)) (wdom os.1 (wshape os d) s₁ (K.trans k₁ kt)))
    (b s₂ (K.trans (K.trans k₂ kt') hs') (rs x' (K.trans k₂ kt')) (wdom os.1 (wshape os d') s₂ (K.trans k₂ kt')))
    w (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw'))

include H r rr in
/-- The induction hypotheses of the paired steps at two related families are related at related positions,
between the codes of the motive at the sections of subtrees. -/
theorem pψ_rel :
    rel (c u (K.trans ku (K.trans (K.trans k₁ kt) hs)) (pF S os d φ s₁ (K.trans k₁ kt) u ku y e)
        (sdom os ((pC S os d φ G).1 s₁ (K.trans k₁ kt) u ku y e)))
      (c u' (K.trans ku' (K.trans (K.trans k₂ kt') hs')) (pF S os d' φ' s₂ (K.trans k₂ kt') u' ku' y' e')
        (sdom os ((pC S os d' φ' G').1 s₂ (K.trans k₂ kt') u' ku' y' e'))) w kw kw'
      (rs (pψ S os d φ G s₁ (K.trans k₁ kt) u ku y e) kw)
      (rs (pψ S os d' φ' G' s₂ (K.trans k₂ kt') u' ku' y' e') kw') :=
  ssnd_rel_res os (G.1 _ _ _ _) (G'.1 _ _ _ _)
    (pcore S os d φ d' φ' kt kt' H r k₁ ku y e k₂ ku' y' e' kw kw' rr)

end Two

section One

variable {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} (d : D s hs x)
  (φ : ∀ u (ku : K.le u s) (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y →
    Sec.{v, u} (SgL DW N) u (K.trans ku hs))
  (G : WGood (E := E) b (.sigma DW (.w D a b E) c) x d φ)

/-- The induction hypotheses of the paired step at a good family are good. -/
theorem pψ_good : WDGood os x (wshape os d) (pF S os d φ) (pC S os d φ G) (pψ S os d φ G) :=
  ⟨fun _ _ _ _ _ _ => ssnd_el (G.1 _ _ _ _), fun _ k₁ _ ku y e _ k₂ _ ku' y' e' _ kw kw' rr =>
    pψ_rel S os d φ d φ G G (K.refl s) (K.refl s) (wgood_two os d φ G) (el_rel a (wshape os d)) k₁ ku y e k₂ ku'
      y' e' kw kw' rr⟩

variable (A : WDAlg os)

/-- The paired step at a good family of results in the sum of the motive: the pair of the node at the first
projections of the results and the dependent step at their second projections. -/
def pstep : Sec.{v, u} (SgL DW N) s hs :=
  spair S os (wsup os.1 x (wshape os d) (pF S os d φ))
    (wsup_el os.1 x (wshape os d) (pF S os d φ) (pC S os d φ G).1 (pC S os d φ G).2)
    (A.step s hs x (wshape os d) (pF S os d φ) (pC S os d φ G) (pψ S os d φ G))
    (A.step_el s hs x (wshape os d) (pF S os d φ) (pC S os d φ G) (pψ S os d φ G) (pψ_good S os d φ G))

/-- The paired step at a good family is an element of the sum of the motive. -/
theorem pstep_el : el (.sigma DW (.w D a b E) c) s hs (pstep S os d φ G A) :=
  spair_el S os _ _ _ _

end One

section Two

variable {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} (d : D s hs x)
  (φ : ∀ u (ku : K.le u s) (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y →
    Sec.{v, u} (SgL DW N) u (K.trans ku hs))
  {s' : K.P} {hs' : K.le s' p} {x' : Sec.{v, u} L s' hs'} (d' : D s' hs' x')
  (φ' : ∀ u (ku : K.le u s') (y : Sec.{v, u} (M s' hs' x' d') u ku), E s' hs' x' d' u ku y →
    Sec.{v, u} (SgL DW N) u (K.trans ku hs'))
  (G : WGood (E := E) b (.sigma DW (.w D a b E) c) x d φ)
  (G' : WGood (E := E) b (.sigma DW (.w D a b E) c) x' d' φ')
  (A : WDAlg os) {t : K.P} (kt : K.le t s) (kt' : K.le t s') (H : WRel₂ a b c d φ d' φ' kt kt')
  (r : rel a a t (K.trans kt hs) (K.trans kt' hs') (rs x kt) (rs x' kt'))

include H r in
/-- The paired steps at two good families at two shapes are related at a stage below the stages of both, when the
shapes are related there and the families are related at related positions. -/
theorem pstep_rel :
    rel (.sigma DW (.w D a b E) c) (.sigma DW (.w D a b E) c) t (K.trans kt hs) (K.trans kt' hs')
      (rs (pstep S os d φ G A) kt) (rs (pstep S os d' φ' G' A) kt') := by
  have hx := wshape os d
  have hx' := wshape os d'
  have C := pC S os d φ G
  have C' := pC S os d' φ' G'
  have gψ := pψ_good S os d φ G
  have gψ' := pψ_good S os d' φ' G'
  have Z : el (.w D a b E) s hs (wsup os.1 x hx (pF S os d φ)) := wsup_el os.1 x hx _ C.1 C.2
  have Z' : el (.w D a b E) s' hs' (wsup os.1 x' hx' (pF S os d' φ')) := wsup_el os.1 x' hx' _ C'.1 C'.2
  have HF : ∀ s₁ (k₁ : K.le s₁ t) u (ku : K.le u s₁) y e s₂ (k₂ : K.le s₂ t) u' (ku' : K.le u' s₂) y' e' w
      (kw : K.le w u) (kw' : K.le w u'),
      rel (b s₁ (K.trans k₁ (K.trans kt hs)) (rs (rs x kt) k₁) (wdom os.1 (el_mono a hx t kt) s₁ k₁))
        (b s₂ (K.trans k₂ (K.trans kt' hs')) (rs (rs x' kt') k₂) (wdom os.1 (el_mono a hx' t kt') s₂ k₂)) w
        (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw') →
      rel (.w D a b E) (.w D a b E) w (K.trans kw (K.trans ku (K.trans k₁ (K.trans kt hs))))
        (K.trans kw' (K.trans ku' (K.trans k₂ (K.trans kt' hs'))))
        (rs (pF S os d φ s₁ (K.trans k₁ kt) u ku y e) kw) (rs (pF S os d' φ' s₂ (K.trans k₂ kt') u' ku' y' e') kw') ∧
      rel (c u (K.trans ku (K.trans k₁ (K.trans kt hs))) (pF S os d φ s₁ (K.trans k₁ kt) u ku y e)
          (sdom os (C.1 s₁ (K.trans k₁ kt) u ku y e)))
        (c u' (K.trans ku' (K.trans k₂ (K.trans kt' hs'))) (pF S os d' φ' s₂ (K.trans k₂ kt') u' ku' y' e')
          (sdom os (C'.1 s₂ (K.trans k₂ kt') u' ku' y' e'))) w kw kw'
        (rs (pψ S os d φ G s₁ (K.trans k₁ kt) u ku y e) kw)
        (rs (pψ S os d' φ' G' s₂ (K.trans k₂ kt') u' ku' y' e') kw') :=
    fun _ k₁ _ ku y e _ k₂ _ ku' y' e' _ kw kw' rr =>
      ⟨pF_rel S os d φ d' φ' G G' kt kt' H r k₁ ku y e k₂ ku' y' e' kw kw' rr,
        pψ_rel S os d φ d' φ' G G' kt kt' H r k₁ ku y e k₂ ku' y' e' kw kw' rr⟩
  have R₁ : rel (.w D a b E) (.w D a b E) t (K.trans kt hs) (K.trans kt' hs')
      (wsup os.1 (rs x kt) (el_mono a hx t kt) (fun s₁ k => pF S os d φ s₁ (K.trans k kt)))
      (wsup os.1 (rs x' kt') (el_mono a hx' t kt') (fun s₁ k => pF S os d' φ' s₁ (K.trans k kt'))) :=
    wsup_rel os.1 (rs x kt) (el_mono a hx t kt) (fun s₁ k => pF S os d φ s₁ (K.trans k kt)) (rs x' kt')
      (el_mono a hx' t kt') (fun s₁ k => pF S os d' φ' s₁ (K.trans k kt')) (C.res kt).1 (C'.res kt').1 r
      (fun s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr => (HF s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr).1)
  have X₃ := A.step_rel t (K.trans kt hs) (rs x kt) (el_mono a hx t kt) (fun s₁ k => pF S os d φ s₁ (K.trans k kt))
    (C.res kt) (fun s₁ k => pψ S os d φ G s₁ (K.trans k kt)) (rs x' kt') (el_mono a hx' t kt')
    (fun s₁ k => pF S os d' φ' s₁ (K.trans k kt')) (C'.res kt') (fun s₁ k => pψ S os d' φ' G' s₁ (K.trans k kt'))
    (gψ.res kt) (gψ'.res kt') r HF
  have X₂ := A.step_res s hs x hx (pF S os d φ) C (pψ S os d φ G) gψ t kt
  have X₂' := A.step_res s' hs' x' hx' (pF S os d' φ') C' (pψ S os d' φ' G') gψ' t kt'
  have X₁ := spair_snd S os (wsup os.1 x hx (pF S os d φ)) Z
    (A.step s hs x hx (pF S os d φ) C (pψ S os d φ G))
    (A.step_el s hs x hx (pF S os d φ) C (pψ S os d φ G) gψ) t kt
  have X₁' := spair_snd S os (wsup os.1 x' hx' (pF S os d' φ')) Z'
    (A.step s' hs' x' hx' (pF S os d' φ') C' (pψ S os d' φ' G'))
    (A.step_el s' hs' x' hx' (pF S os d' φ') C' (pψ S os d' φ' G') gψ') t kt'
  have E₀ := el_rel (.w D a b E) (el_mono (.w D a b E) Z t kt)
  have E₀' := el_rel (.w D a b E) (el_mono (.w D a b E) Z' t kt')
  refine srel_intro os (el_mono _ (pstep_el S os d φ G A) t kt) (el_mono _ (pstep_el S os d' φ' G' A) t kt') R₁ ?_
  exact coh_trans os.2.1 os.2.2.2 (rel_symm _ _ X₁)
    (coh_trans os.2.1 os.2.2.2 X₂
      (coh_trans os.2.1 os.2.2.2 X₃ (coh_trans os.2.1 os.2.2.2 (rel_symm _ _ X₂') X₁' E₀' E₀') R₁ E₀') E₀ R₁)
    E₀ R₁

end Two

end Step

/-! ## The algebra of the fold -/

section Fold

variable (S : Base.Amalg Bs) (os : Ok (.sigma DW (.w D a b E) c))

section Tot

variable {s : K.P} {hs : K.le s p} {x : Sec.{v, u} L s hs} (d : D s hs x)
  (φ : ∀ u (ku : K.le u s) (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y →
    Sec.{v, u} (fun q h => PVal (SgL DW N q h)) u (K.trans ku hs))
  (g : Good (LE.Target.partT (qTarget S os)) (WB b b) x d φ)

/-- The values of a good family of partial results. -/
def ptotF : ∀ u (ku : K.le u s) (y : Sec.{v, u} (M s hs x d) u ku), E s hs x d u ku y →
    Sec.{v, u} (SgL DW N) u (K.trans ku hs) :=
  fun u ku y e => LE.Target.ptot (φ u ku y e) (LE.Target.pel_dom (qTarget S os) (g.1 u ku y e))

/-- The values of a good family of partial results are a good family of results in the sum of the motive. -/
theorem ptotF_good : WGood (E := E) b (.sigma DW (.w D a b E) c) x d (ptotF S os d φ g) :=
  ⟨fun u ku y e => LE.Target.pel_el (qTarget S os) (g.1 u ku y e), fun u ku w kw y y' e e' r =>
    LE.Target.ptot_r (qTarget S os) (g.2 u ku w kw y y' e e' r)
      (fun w' kw' => LE.Target.pel_dom (qTarget S os) (g.1 u ku y e) w' (K.trans kw' kw))
      (LE.Target.pel_dom (qTarget S os) (g.1 w (K.trans kw ku) y' e'))⟩

end Tot

variable (A : WDAlg os)

/-- The algebra of the fold in the partial elements of the sum of the motive. The step at a family of partial
results is defined when the family is good, and its value is then the paired step at the values. -/
def WDAlg.toAlg : Alg (E := E) (LE.Target.partT (qTarget S os)) (WA a a) (WB b b) p where
  step := fun _ _ x d φ t kt =>
    ⟨Good (LE.Target.partT (qTarget S os)) (WB b b) x d φ,
      fun g => pstep S os d (ptotF S os d φ g) (ptotF_good S os d φ g) A t kt⟩
  step_el := fun _ _ _ d φ _ g => ⟨fun _ _ => g, pstep_el S os d (ptotF S os d φ g) (ptotF_good S os d φ g) A⟩
  step_rel := fun _ _ _ d φ _ _ _ d' φ' t kt kt' _ g g' hA hB =>
    LE.Target.ptot_r_intro (qTarget S os) (fun _ _ => g) (fun _ _ => g')
      (pstep_rel S os d (ptotF S os d φ g) d' (ptotF S os d' φ' g') (ptotF_good S os d φ g)
        (ptotF_good S os d' φ' g') A kt kt'
        (fun u ku y e u' ku' y' e' w kw kw' rr =>
          rel_trans_self os
            (LE.Target.ptot_r (qTarget S os)
              ((hB u ku w kw).1 y (rs y' kw') e (wposE os (el_mono _ (wposEl os e') w kw')) rr)
              (fun w' kw'' => LE.Target.pel_dom (qTarget S os) (g.1 u (K.trans ku kt) y e) w' (K.trans kw'' kw))
              (LE.Target.pel_dom (qTarget S os) (g'.1 w (K.trans kw (K.trans ku kt')) (rs y' kw')
                (wposE os (el_mono _ (wposEl os e') w kw')))))
            (rel_symm _ _ ((ptotF_good S os d' φ' g').2 u' (K.trans ku' kt') w kw' y' (rs y' kw') e'
              (wposE os (el_mono _ (wposEl os e') w kw')) (el_rel _ (el_mono _ (wposEl os e') w kw')))))
        (hA t (K.refl t)))

/-! ## The fold into the sum of the motive -/

section Rec

variable {q : K.P} {h : K.le q p}

/-- The fold of an element of the W-type into the sum of the motive: the value of the fold into the partial
elements of the sum, which is defined at an element. -/
def wpair (z : Sec.{v, u} (Tr L D M E) q h) (hz : el (.w D a b E) q h z) : Sec.{v, u} (SgL DW N) q h :=
  LE.Target.ptot (foldTS (A.toAlg S os) z hz h)
    (LE.Target.pel_dom (qTarget S os) (foldTS_el (A.toAlg S os) hz h))

/-- The fold of an element is an element of the sum of the motive. -/
theorem wpair_el {z : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z) :
    el (.sigma DW (.w D a b E) c) q h (wpair S os A z hz) :=
  LE.Target.pel_el (qTarget S os) (foldTS_el (A.toAlg S os) hz h)

/-- The fold respects the relation of the W-type. -/
theorem wpair_rel {z z' : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z)
    (hz' : el (.w D a b E) q h z') (R : rel (.w D a b E) (.w D a b E) q h h z z') :
    rel (.sigma DW (.w D a b E) c) (.sigma DW (.w D a b E) c) q h h (wpair S os A z hz) (wpair S os A z' hz') :=
  LE.Target.ptot_r (qTarget S os) (foldTS_resp (A.toAlg S os) hz hz' h R) _ _

/-- The fold commutes with restriction, up to the relation of the sum. -/
theorem wpair_res {z : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z) (s : K.P) (k : K.le s q) :
    rel (.sigma DW (.w D a b E) c) (.sigma DW (.w D a b E) c) s (K.trans k h) (K.trans k h)
      (rs (wpair S os A z hz) k) (wpair S os A (rs z k) (el_mono (.w D a b E) hz s k)) :=
  LE.Target.ptot_r (qTarget S os) (foldTS_res (A.toAlg S os) hz h s k)
    (fun w kw => LE.Target.pel_dom (qTarget S os) (foldTS_el (A.toAlg S os) hz h) w (K.trans kw k))
    (LE.Target.pel_dom (qTarget S os) (foldTS_el (A.toAlg S os) (el_mono (.w D a b E) hz s k) (K.trans k h)))

/-- The families of the folds at the sections of subtrees of a node are good. -/
theorem wpair_good (x : Sec.{v, u} L q h) (hx : el a q h x) (F : WFam os.1 x hx) (C : WCoh os.1 x hx F) :
    WGood (E := E) b (.sigma DW (.w D a b E) c) x (wdom os.1 hx q (K.refl q)) (fun u ku y e =>
      wpair S os A (F q (K.refl q) u ku y e) (C.1 q (K.refl q) u ku y e)) :=
  ⟨fun u ku y e => wpair_el S os A (C.1 q (K.refl q) u ku y e), fun u ku w kw y y' e e' r =>
    rel_trans_self os (wpair_res S os A (C.1 q (K.refl q) u ku y e) w kw)
      (wpair_rel S os A _ _ (C.2 q (K.refl q) u ku y e q (K.refl q) w (K.trans kw ku) y' e' w kw (K.refl w) r))⟩

/-- The computation rule of the fold: the fold at a node is related to the paired step at the folds at the
sections of subtrees. -/
theorem wpair_sup (x : Sec.{v, u} L q h) (hx : el a q h x) (F : WFam os.1 x hx) (C : WCoh os.1 x hx F) :
    rel (.sigma DW (.w D a b E) c) (.sigma DW (.w D a b E) c) q h h
      (wpair S os A (wsup os.1 x hx F) (wsup_el os.1 x hx F C.1 C.2))
      (pstep S os (wdom os.1 hx q (K.refl q)) (fun u ku y e =>
        wpair S os A (F q (K.refl q) u ku y e) (C.1 q (K.refl q) u ku y e)) (wpair_good S os A x hx F C) A) := by
  have g₂ : Good (LE.Target.partT (qTarget S os)) (WB b b) x (wdom os.1 hx q (K.refl q)) (fun u ku y e =>
      foldTS (A.toAlg S os) (F q (K.refl q) u ku y e) (C.1 q (K.refl q) u ku y e) (K.trans ku h)) :=
    ⟨fun u ku y e => foldTS_el (A.toAlg S os) _ _, fun u ku w kw y y' e e' r =>
      (LE.Target.partT (qTarget S os)).r_trans
        (foldTS_res (A.toAlg S os) (C.1 q (K.refl q) u ku y e) (K.trans ku h) w kw)
        (foldTS_resp (A.toAlg S os) _ _ _
          (C.2 q (K.refl q) u ku y e q (K.refl q) w (K.trans kw ku) y' e' w kw (K.refl w) r))⟩
  exact LE.Target.ptot_r (qTarget S os)
    (foldTS_sup (A.toAlg S os) h x (wdom os.1 hx) F C.1 (fun s k => rel_mono a a q h h x x (el_rel a hx) s k) C.2
      (wsup_el os.1 x hx F C.1 C.2))
    (LE.Target.pel_dom (qTarget S os) (foldTS_el (A.toAlg S os) (wsup_el os.1 x hx F C.1 C.2) h))
    (fun _ _ => g₂)

end Rec

/-! ## The first projection of the fold -/

section Fst

/-- The sections of subtrees of a node at the cast of a position and at a related position are related. -/
theorem wsub_pos {s : K.P} {hs : K.le s p} (x : Sec.{v, u} L s hs) (hx : el a s hs x) (F : WFam os.1 x hx)
    (C : WCoh os.1 x hx F) {s₁ : K.P} (k₁ : K.le s₁ s) {u : K.P} (ku : K.le u s₁)
    (y : Sec.{v, u} (M s₁ (K.trans k₁ hs) (rs x k₁) (wdom os.1 hx s₁ k₁)) u ku)
    (e : E s₁ (K.trans k₁ hs) (rs x k₁) (wdom os.1 hx s₁ k₁) u ku y) {s₂ : K.P} (k₂ : K.le s₂ s) {u' : K.P}
    (ku' : K.le u' s₂) (y' : Sec.{v, u} (M s₂ (K.trans k₂ hs) (rs x k₂) (wdom os.1 hx s₂ k₂)) u' ku')
    (e' : E s₂ (K.trans k₂ hs) (rs x k₂) (wdom os.1 hx s₂ k₂) u' ku' y') {w : K.P} (kw : K.le w u)
    (kw' : K.le w u')
    (rr : rel (b s₁ (K.trans k₁ hs) (rs x k₁) (wdom os.1 hx s₁ k₁)) (b s₂ (K.trans k₂ hs) (rs x k₂)
      (wdom os.1 hx s₂ k₂)) w (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw')) :
    rel (.w D a b E) (.w D a b E) w (K.trans kw (K.trans (K.trans ku k₁) hs))
      (K.trans kw' (K.trans ku' (K.trans k₂ hs)))
      (rs (F s (K.refl s) u (K.trans ku k₁) (wpos S os.1 (wdom os.1 hx s (K.refl s)) hx k₁ ku y e)
        (wposE os (wpos_el S os.1 (wdom os.1 hx s (K.refl s)) hx k₁ ku y e))) kw)
      (rs (F s₂ k₂ u' ku' y' e') kw') :=
  C.2 s (K.refl s) u (K.trans ku k₁) _ _ s₂ k₂ u' ku' y' e' w kw kw'
    (coh_trans os.1.2.1 os.1.2.2.2.1
      (rel_symm _ _ (rel_mono _ _ u _ _ _ _ (wpos_rel S os.1 (wdom os.1 hx s (K.refl s)) hx k₁ ku y e) w kw)) rr
      (rel_mono a a s hs hs x x (el_rel a hx) w (K.trans (K.trans kw ku) k₁))
      (rel_mono a a s hs hs x x (el_rel a hx) w (K.trans (K.trans kw ku) k₁)))

/-- The first projection of the fold at an element of the W-type is related to the element. -/
theorem wpair_fst {q : K.P} {h : K.le q p} (z : Sec.{v, u} (Tr L D M E) q h) (hz : el (.w D a b E) q h z) :
    rel (.w D a b E) (.w D a b E) q h h (sfst (wpair S os A z hz)) z := by
  refine w_ind S os.1 (fun s hs z => ∀ hz, rel (.w D a b E) (.w D a b E) s hs hs (sfst (wpair S os A z hz)) z)
    ?_ ?_ ?_ z hz hz
  · exact fun s hs z z' hz hz' r H hz'' =>
      rel_trans_self os.1 (sfst_rel os (wpair_el S os A hz'') (wpair_el S os A hz)
        (wpair_rel S os A hz'' hz (rel_symm _ _ r))) (rel_trans_self os.1 (H hz) r)
  · exact fun s hs z _ H hz' => rel_loc _ _ s hs hs _ _ (Loc.mono (fun t kt Ht =>
      rel_trans_self os.1 (sfst_res (wpair_el S os A hz') t kt)
        (rel_trans_self os.1 (sfst_rel os (el_mono _ (wpair_el S os A hz') t kt) (wpair_el S os A _)
          (wpair_res S os A hz' t kt)) (Ht (el_mono (.w D a b E) hz' t kt)))) H)
  · intro s hs x hx F C IH hz'
    refine rel_trans_self os.1 (sfst_rel os (wpair_el S os A hz') (pstep_el S os _ _ _ A)
      (wpair_sup S os A x hx F C)) ?_
    exact wsup_rel os.1 x hx _ x hx F (pC S os _ _ (wpair_good S os A x hx F C)).1 C.1 (el_rel a hx)
      (fun s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr =>
        rel_trans_self os.1 (rel_mono _ _ u _ _ _ _ (IH s (K.refl s) u (K.trans ku k₁) _ _ (C.1 _ _ _ _ _ _)) w kw)
          (wsub_pos S os x hx F C k₁ ku y e k₂ ku' y' e' kw kw' rr))

end Fst

/-! ## The eliminator -/

section Elim

variable {q : K.P} {h : K.le q p}

/-- The dependent eliminator of the W-type: the cast of the second projection of the fold at `z`, from the code
of the motive at the first projection to the code of the motive at `z`. -/
def welim (z : Sec.{v, u} (Tr L D M E) q h) (hz : el (.w D a b E) q h z) :
    Sec.{v, u} (N q h z (sdom os hz)) q (K.refl q) :=
  coe S (os.2.2.1 q h (sfst (wpair S os A z hz)) (sfst_dom (wpair S os A z hz))) (os.2.2.1 q h z (sdom os hz))
    (os.2.2.2 q h (sfst (wpair S os A z hz)) (sfst_dom (wpair S os A z hz)) q (K.refl q) z (sdom os hz)
      (wpair_fst S os A z hz))
    (ssnd (wpair S os A z hz)) (ssnd_el (wpair_el S os A hz))

/-- The eliminator at an element of the W-type is an element of the motive at that element. -/
theorem welim_el (z : Sec.{v, u} (Tr L D M E) q h) (hz : el (.w D a b E) q h z) :
    el (c q h z (sdom os hz)) q (K.refl q) (welim S os A z hz) :=
  coe_el S _ _ _ _

/-- The second projection of the fold is related to the eliminator. -/
theorem welim_snd (z : Sec.{v, u} (Tr L D M E) q h) (hz : el (.w D a b E) q h z) :
    rel (c q h (sfst (wpair S os A z hz)) (sfst_dom (wpair S os A z hz))) (c q h z (sdom os hz)) q (K.refl q)
      (K.refl q) (ssnd (wpair S os A z hz)) (welim S os A z hz) :=
  coe_rel S _ _ _ _

end Elim

/-- The eliminator respects the relation of the W-type, across stages: at two elements at two stages whose
restrictions to a common later stage are related, the restrictions of its values are related, between the codes of
the motive at the two elements. -/
theorem welim_rel_res {u : K.P} {hu : K.le u p} {u' : K.P} {hu' : K.le u' p} {z : Sec.{v, u} (Tr L D M E) u hu}
    {z' : Sec.{v, u} (Tr L D M E) u' hu'} (hz : el (.w D a b E) u hu z) (hz' : el (.w D a b E) u' hu' z')
    {w : K.P} (kw : K.le w u) (kw' : K.le w u')
    (R : rel (.w D a b E) (.w D a b E) w (K.trans kw hu) (K.trans kw' hu') (rs z kw) (rs z' kw')) :
    rel (c u hu z (sdom os hz)) (c u' hu' z' (sdom os hz')) w kw kw' (rs (welim S os A z hz) kw)
      (rs (welim S os A z' hz') kw') := by
  have RR : rel (.sigma DW (.w D a b E) c) (.sigma DW (.w D a b E) c) w (K.trans kw hu) (K.trans kw' hu')
      (rs (wpair S os A z hz) kw) (rs (wpair S os A z' hz') kw') :=
    rel_trans_self os (wpair_res S os A hz w kw)
      (rel_trans_self os (wpair_rel S os A _ _ R) (rel_symm _ _ (wpair_res S os A hz' w kw')))
  have F₁ : rel (.w D a b E) (.w D a b E) w (K.trans kw hu) (K.trans kw hu) (rs z kw)
      (rs (sfst (wpair S os A z hz)) kw) :=
    rel_symm _ _ (rel_mono _ _ u hu hu _ _ (wpair_fst S os A z hz) w kw)
  have F₂ : rel (.w D a b E) (.w D a b E) w (K.trans kw hu) (K.trans kw' hu') (rs (sfst (wpair S os A z hz)) kw)
      (rs (sfst (wpair S os A z' hz')) kw') :=
    sfst_rel_res os (wpair_el S os A hz) (wpair_el S os A hz') RR
  have F₃ : rel (.w D a b E) (.w D a b E) w (K.trans kw' hu') (K.trans kw' hu')
      (rs (sfst (wpair S os A z' hz')) kw') (rs z' kw') :=
    rel_mono _ _ u' hu' hu' _ _ (wpair_fst S os A z' hz') w kw'
  exact coh_trans os.2.1 os.2.2.2
    (rel_symm _ _ (rel_mono _ _ u (K.refl u) (K.refl u) _ _ (welim_snd S os A z hz) w kw))
    (coh_trans os.2.1 os.2.2.2 (ssnd_rel_res os (wpair_el S os A hz) (wpair_el S os A hz') RR)
      (rel_mono _ _ u' (K.refl u') (K.refl u') _ _ (welim_snd S os A z' hz') w kw') F₂ F₃)
    F₁ (rel_trans_self os.1 F₂ F₃)

section Elim

variable {q : K.P} {h : K.le q p}

/-- The eliminator respects the relation of the W-type: its values at two related elements are related, between
the codes of the motive at the two elements. -/
theorem welim_rel {z z' : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z)
    (hz' : el (.w D a b E) q h z') (R : rel (.w D a b E) (.w D a b E) q h h z z') :
    rel (c q h z (sdom os hz)) (c q h z' (sdom os hz')) q (K.refl q) (K.refl q) (welim S os A z hz)
      (welim S os A z' hz') :=
  welim_rel_res S os A hz hz' (K.refl q) (K.refl q) R

/-- The eliminator commutes with restriction, up to the cast: the restriction of its value at `z` is related to
its value at the restriction of `z`, between the codes of the motive at `z` and at its restriction. -/
theorem welim_res {z : Sec.{v, u} (Tr L D M E) q h} (hz : el (.w D a b E) q h z) (s : K.P) (k : K.le s q) :
    rel (c q h z (sdom os hz)) (c s (K.trans k h) (rs z k) (sdom os (el_mono (.w D a b E) hz s k))) s k (K.refl s)
      (rs (welim S os A z hz) k) (welim S os A (rs z k) (el_mono (.w D a b E) hz s k)) :=
  welim_rel_res S os A hz (el_mono (.w D a b E) hz s k) k (K.refl s)
    (el_rel (.w D a b E) (el_mono (.w D a b E) hz s k))

/-- The eliminators at the sections of subtrees of a node are a good family of induction hypotheses. -/
theorem welim_good (x : Sec.{v, u} L q h) (hx : el a q h x) (F : WFam os.1 x hx) (C : WCoh os.1 x hx F) :
    WDGood os x hx F C (fun s k u ku y e => welim S os A (F s k u ku y e) (C.1 s k u ku y e)) :=
  ⟨fun _ _ _ _ _ _ => welim_el S os A _ _, fun s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr =>
    welim_rel_res S os A (C.1 s₁ k₁ u ku y e) (C.1 s₂ k₂ u' ku' y' e') kw kw'
      (C.2 s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr)⟩

/-- The computation rule: the eliminator at the node with the shape `x` and the sections of subtrees `F` is
related, in the code of the motive at the node, to the dependent step at `x`, `F` and the eliminators at the
sections of subtrees. -/
theorem welim_sup (x : Sec.{v, u} L q h) (hx : el a q h x) (F : WFam os.1 x hx) (C : WCoh os.1 x hx F) :
    rel (c q h (wsup os.1 x hx F) (sdom os (wsup_el os.1 x hx F C.1 C.2)))
      (c q h (wsup os.1 x hx F) (sdom os (wsup_el os.1 x hx F C.1 C.2))) q (K.refl q) (K.refl q)
      (welim S os A (wsup os.1 x hx F) (wsup_el os.1 x hx F C.1 C.2))
      (A.step q h x hx F C (fun s k u ku y e => welim S os A (F s k u ku y e) (C.1 s k u ku y e))) := by
  have Z := wsup_el os.1 x hx F C.1 C.2
  have G := wpair_good S os A x hx F C
  have P := pstep_el S os (wdom os.1 hx q (K.refl q)) _ G A
  have T₁ := rel_symm _ _ (welim_snd S os A (wsup os.1 x hx F) Z)
  have T₂ := ssnd_rel os (wpair_el S os A Z) P (wpair_sup S os A x hx F C)
  have T₃ := ssnd_spair S os (wsup os.1 x hx (pF S os (wdom os.1 hx q (K.refl q)) (fun u ku y e =>
      wpair S os A (F q (K.refl q) u ku y e) (C.1 q (K.refl q) u ku y e))))
    (wsup_el os.1 x hx _ (pC S os _ _ G).1 (pC S os _ _ G).2)
    (A.step q h x hx _ (pC S os _ _ G) (pψ S os _ _ G))
    (A.step_el q h x hx _ (pC S os _ _ G) (pψ S os _ _ G) (pψ_good S os _ _ G))
  have HC : ∀ s₁ (k₁ : K.le s₁ q) u (ku : K.le u s₁) y e s₂ (k₂ : K.le s₂ q) u' (ku' : K.le u' s₂) y' e' w
      (kw : K.le w u) (kw' : K.le w u'),
      rel (b s₁ (K.trans k₁ h) (rs x k₁) (wdom os.1 hx s₁ k₁)) (b s₂ (K.trans k₂ h) (rs x k₂) (wdom os.1 hx s₂ k₂))
        w (K.trans kw ku) (K.trans kw' ku') (rs y kw) (rs y' kw') →
      rel (.w D a b E) (.w D a b E) w (K.trans kw (K.trans ku (K.trans k₁ h)))
        (K.trans kw' (K.trans ku' (K.trans k₂ h)))
        (rs (pF S os (wdom os.1 hx q (K.refl q)) (fun u ku y e =>
          wpair S os A (F q (K.refl q) u ku y e) (C.1 q (K.refl q) u ku y e)) s₁ k₁ u ku y e) kw)
        (rs (F s₂ k₂ u' ku' y' e') kw') :=
    fun s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr =>
      rel_trans_self os.1 (rel_mono _ _ u _ _ _ _ (wpair_fst S os A _ (C.1 q (K.refl q) u (K.trans ku k₁) _ _)) w kw)
        (wsub_pos S os x hx F C k₁ ku y e k₂ ku' y' e' kw kw' rr)
  have T₄ := A.step_rel q h x hx _ (pC S os _ _ G) (pψ S os _ _ G) x hx F C
    (fun s k u ku y e => welim S os A (F s k u ku y e) (C.1 s k u ku y e)) (pψ_good S os _ _ G)
    (welim_good S os A x hx F C) (el_rel a hx)
    (fun s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr =>
      ⟨HC s₁ k₁ u ku y e s₂ k₂ u' ku' y' e' w kw kw' rr,
        coh_trans os.2.1 os.2.2.2
          (rel_mono _ _ u (K.refl u) (K.refl u) _ _
            (welim_snd S os A _ (C.1 q (K.refl q) u (K.trans ku k₁) _
              (wposE os (wpos_el S os.1 (wdom os.1 hx q (K.refl q)) hx k₁ ku y e)))) w kw)
          (welim_rel_res S os A (C.1 q (K.refl q) u (K.trans ku k₁) _ _) (C.1 s₂ k₂ u' ku' y' e') kw kw'
            (wsub_pos S os x hx F C k₁ ku y e k₂ ku' y' e' kw kw' rr))
          (rel_mono _ _ u _ _ _ _ (wpair_fst S os A _ (C.1 q (K.refl q) u (K.trans ku k₁) _ _)) w kw)
          (wsub_pos S os x hx F C k₁ ku y e k₂ ku' y' e' kw kw' rr)⟩)
  have W₁ := rel_symm _ _ (wpair_fst S os A (wsup os.1 x hx F) Z)
  have W₂ := sfst_rel os (wpair_el S os A Z) P (wpair_sup S os A x hx F C)
  have W₃ : rel (.w D a b E) (.w D a b E) q h h (wsup os.1 x hx (pF S os (wdom os.1 hx q (K.refl q))
      (fun u ku y e => wpair S os A (F q (K.refl q) u ku y e) (C.1 q (K.refl q) u ku y e)))) (wsup os.1 x hx F) :=
    wsup_rel os.1 x hx _ x hx F (pC S os _ _ G).1 C.1 (el_rel a hx) HC
  exact coh_trans os.2.1 os.2.2.2 T₁
    (coh_trans os.2.1 os.2.2.2 T₂ (coh_trans os.2.1 os.2.2.2 T₃ T₄ (el_rel _ (wsup_el os.1 x hx _
      (pC S os _ _ G).1 (pC S os _ _ G).2)) W₃) W₂ W₃)
    W₁ (rel_trans_self os.1 W₂ W₃)

end Elim

end Fold

end Cd

end Sheaf.Glue
