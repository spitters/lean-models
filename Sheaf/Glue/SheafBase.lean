/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.Basic

/-!
# The sheaves of the library are base families

Let `K` be a preorder with a topology. A base family (`Base`) with elements (`Base.Strict`), amalgamation and cast
(`Base.Amalg`) is the interface of the base types of the universe of sheaves with gluing. This file shows that the
sheaves of `Sheaf/Basic.lean` satisfy it.

* `Base.ofSheaf A`, for a type `A` over the terminal context: one base code at every stage, the local values at a
  stage are the values of `A` there. Two raw elements are related when, on a cover, the value of each at a stage
  restricts to the value of the other at every later stage. The elements are the raw elements whose value at a stage
  restricts to the value at every later stage (`Base.ofSheafStrict`). For a sheaf `A` the amalgamation is that of
  `A` at every stage, and the cast is the identity (`Base.Amalg.ofSheaf`).
* `Base.ofSheaf_r_iff`: for a separated `A`, two elements are related exactly when their values at the stage are
  equal. `Base.ofSheaf_el_ofElem`: the restrictions of a value of `A` form an element, and every element is related
  to the restrictions of its value at the stage (`Base.ofSheaf_r_ofElem`). So the elements at a stage, up to the
  relation, are the values of `A` at that stage up to its equality.
* `Base.ofSheafCtx A`, for a type `A` over a context `Γ`: the base codes at a stage are the elements of `Γ` there,
  and the local values of `γ` at a later stage are the values of `A` over the chosen restriction of `γ`. Two base
  codes are equal at a stage when their chosen restrictions are equal on a cover (`CEq`). Two raw elements over two
  base codes are related when the codes are equal and, on a cover, the value of each restricts to the value of the
  other along every edge between the chosen restrictions (`CRel`). The relation `CRel` alone holds for all raw
  elements over two elements of the context with no edge between their restrictions; with the equality of the
  codes, related elements have equal codes (`Base.ofSheafCtx_r_e`), and between two elements of the context with no
  edge the relation holds only where the empty sieve covers, as for the sum and for the constant sheaves. For a
  sheaf `A` the cast is the amalgamation, over that cover, of the restrictions along the equalities
  (`Base.Amalg.ofSheafCtx`). No hypothesis on `Γ` is used.
-/

set_option autoImplicit false

universe v

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K]

/-! ## A type over the terminal context -/

section Closed

variable (A : Ty (unit K))

/-- The restriction relation of a type over the terminal context, along `kt : t ≤ s`. -/
abbrev pR {s t : K.P} (kt : K.le t s) (a : A.V s PUnit.unit) (b : A.V t PUnit.unit) : Prop :=
  A.R (h := kt) (γ := PUnit.unit) (γ' := PUnit.unit) trivial a b

variable {A}

omit [Topology K] in
theorem pR_symm {s : K.P} {k : K.le s s} {a b : A.V s PUnit.unit} (H : pR A k a b) : pR A k b a :=
  A.R_symm (p := s) (r := trivial) H

omit [Topology K] in
theorem pR_trans {s t u : K.P} {kt : K.le t s} {ku : K.le u t} {a : A.V s PUnit.unit}
    {b : A.V t PUnit.unit} {c : A.V u PUnit.unit} (H : pR A kt a b) (H' : pR A ku b c) :
    pR A (K.trans ku kt) a c :=
  A.R_trans (r₁ := trivial) (r₂ := trivial) H H'

omit [Topology K] in
theorem pR_func {s t : K.P} {kt kt' : K.le t s} {a : A.V s PUnit.unit} {b b' : A.V t PUnit.unit}
    (H : pR A kt a b) (H' : pR A kt' a b') : pR A (K.refl t) b b' :=
  A.R_func (r₁ := trivial) (r₂ := trivial) H H'

variable (A)

/-- The relation of two raw elements at a stage below `q`: the value of each restricts to the value of the other at
every later stage. -/
abbrev relAt {q : K.P} (x y : ∀ s, K.le s q → A.V s PUnit.unit) (s : K.P) (k : K.le s q) : Prop :=
  ∀ t (kt : K.le t s), pR A kt (x s k) (y t (K.trans kt k)) ∧ pR A kt (y s k) (x t (K.trans kt k))

/-- The relation of two raw elements: `relAt` on a cover. -/
def Rel {q : K.P} (x y : ∀ s, K.le s q → A.V s PUnit.unit) : Prop := Loc q (relAt A x y)

/-- The elements: the raw elements whose value at a stage restricts to the value at every later stage. -/
def El {q : K.P} (x : ∀ s, K.le s q → A.V s PUnit.unit) : Prop :=
  ∀ s (k : K.le s q) t (kt : K.le t s), pR A kt (x s k) (x t (K.trans kt k))

variable {A}

theorem Rel.mono {q : K.P} {x y : ∀ s, K.le s q → A.V s PUnit.unit} (H : Rel A x y) (s : K.P) (k : K.le s q) :
    Rel A (fun t kt => x t (K.trans kt k)) (fun t kt => y t (K.trans kt k)) :=
  Loc.res (G := relAt A x y) H s k

theorem Rel.loc {q : K.P} {x y : ∀ s, K.le s q → A.V s PUnit.unit}
    (H : Loc q (fun _ k => Rel A (fun t kt => x t (K.trans kt k)) (fun t kt => y t (K.trans kt k)))) : Rel A x y :=
  Loc.join (G := relAt A x y) H

theorem Rel.symm {q : K.P} {x y : ∀ s, K.le s q → A.V s PUnit.unit} (H : Rel A x y) : Rel A y x :=
  Loc.mono (G := relAt A x y) (fun _ _ H t kt => ⟨(H t kt).2, (H t kt).1⟩) H

theorem Rel.eucl {q : K.P} {x y z : ∀ s, K.le s q → A.V s PUnit.unit} (H : Rel A x y) (H' : Rel A x z) :
    Rel A y z :=
  Loc.mono (G := fun s k => relAt A x y s k ∧ relAt A x z s k)
    (fun s _ H t kt => ⟨pR_trans (H.1 s (K.refl s)).2 (H.2 t kt).1, pR_trans (H.2 s (K.refl s)).2 (H.1 t kt).1⟩)
    (Loc.and H H')

theorem Rel.trans {q : K.P} {x y z : ∀ s, K.le s q → A.V s PUnit.unit} (H : Rel A x y) (H' : Rel A y z) :
    Rel A x z :=
  Loc.mono (G := fun s k => relAt A x y s k ∧ relAt A y z s k)
    (fun s _ H t kt => ⟨pR_trans (H.1 s (K.refl s)).1 (H.2 t kt).1, pR_trans (H.2 s (K.refl s)).2 (H.1 t kt).2⟩)
    (Loc.and H H')

theorem El.rel {q : K.P} {x : ∀ s, K.le s q → A.V s PUnit.unit} (H : El A x) : Rel A x x :=
  Loc.unit fun s k t kt => ⟨H s k t kt, H s k t kt⟩

variable (A)

/-- The base family of a type over the terminal context: one base code at every stage, with the values of the type
as local values. All base codes are equal. -/
def Base.ofSheaf : Base.{v, v} K where
  T := fun _ => PUnit
  L := fun _ q _ => A.V q PUnit.unit
  r := fun _ _ _ _ _ x y => Rel A x y
  e := fun _ _ _ _ _ => True
  r_mono := fun H s k => Rel.mono H s k
  r_loc := fun H => Rel.loc H
  e_mono := fun _ _ _ => trivial
  e_loc := fun _ => trivial
  r_symm := fun H => Rel.symm H
  e_symm := fun _ => trivial
  eE := fun _ _ => trivial
  eT := fun _ _ => trivial
  rE := fun _ _ H H' => Rel.eucl H H'
  rT := fun _ _ H H' => Rel.trans H H'

/-- The elements of the base family of a type over the terminal context. -/
instance Base.ofSheafStrict : Base.Strict (Base.ofSheaf A) where
  el := fun _ _ _ x => El A x
  el_mono := fun H _ k s' k' t kt => H s' (K.trans k' k) t kt
  el_rel := fun H => El.rel H

variable {A}

/-! ### The amalgamation -/

section Gl

variable (hA : A.IsSheaf) {q : K.P} (V : Cover K q) (g : ∀ s (k : K.le s q), V.C s k → ∀ t, K.le t s → A.V t PUnit.unit)
  (he : ∀ s k m, El A (g s k m))
  (hc : ∀ s (k : K.le s q) (m : V.C s k) t' (kt : K.le t' s) (m' : V.C t' (K.trans kt k)),
    Rel A (fun u ku => g s k m u (K.trans ku kt)) (g t' (K.trans kt k) m'))

include he hc in
/-- The value of a member of a compatible family at a later member is the value of that member at its own stage. -/
theorem glKey (hs : A.Separated) (s : K.P) (k : K.le s q) (m : V.C s k) (a : K.P) (ka : K.le a s)
    (m' : V.C a (K.trans ka k)) : pR A (K.refl a) (g s k m a ka) (g a (K.trans ka k) m' a (K.refl a)) := by
  refine hs.R_of (Γ := unit K) (h := K.refl a) (γ := PUnit.unit) (γ' := PUnit.unit) trivial
    (allSieve _) (hc s k m a ka m') ?_
  intro b kb Sb γt e a' b' ha hb
  cases γt
  have P : pR A (K.refl b) (g s k m b (K.trans kb ka)) (g a (K.trans ka k) m' b kb) := (Sb b (K.refl b) b (K.refl b)).1
  have h1 : pR A kb (g s k m a ka) (g s k m b (K.trans kb ka)) := he s k m a ka b kb
  have h2 : pR A kb (g a (K.trans ka k) m' a (K.refl a)) (g a (K.trans ka k) m' b kb) :=
    he a (K.trans ka k) m' a (K.refl a) b kb
  exact pR_trans (pR_func ha h1) (pR_trans P (pR_func h2 hb))

/-- The family of the values of the members below a stage, at their own stages. -/
def glFam (s : K.P) (k : K.le s q) : Fam A (Γ := unit K) (p := s) PUnit.unit (Cover.res k V) :=
  fun u ku m γ' _ => match γ' with
    | PUnit.unit => g u (K.trans ku k) m u (K.refl u)

include he hc in
theorem glFam_compat (hs : A.Separated) (s : K.P) (k : K.le s q) : Fam.Compat (glFam V g s k) := by
  intro u w h h' m m' γ' γ'' r r'
  cases γ'
  cases γ''
  exact pR_trans (he u (K.trans h k) m u (K.refl u) w h') (glKey V g he hc hs u (K.trans h k) m w h' m')

/-- The amalgamation of a compatible family of elements: at every stage, the amalgamation in the sheaf of the values
of the members below the stage. -/
def glue (s : K.P) (k : K.le s q) : A.V s PUnit.unit :=
  hA.glue s PUnit.unit (Cover.res k V) (glFam V g s k) (glFam_compat V g he hc hA.separated s k)

/-- The amalgamation at a stage restricts to the value of every member below it. -/
theorem glue_amalg (s : K.P) (k : K.le s q) (u : K.P) (ku : K.le u s) (m : V.C u (K.trans ku k)) :
    pR A ku (glue hA V g he hc s k) (g u (K.trans ku k) m u (K.refl u)) :=
  hA.glue_amalg s PUnit.unit (Cover.res k V) (glFam V g s k) (glFam_compat V g he hc hA.separated s k) u ku m
    PUnit.unit trivial

theorem glue_el : El A (glue hA V g he hc) := by
  intro s k t kt
  refine hA.separated.R_of (Γ := unit K) (h := kt) (γ := PUnit.unit) (γ' := PUnit.unit) trivial
    (Cover.res (K.trans kt k) V).sieve (Cover.sieve_dense _) ?_
  intro a ka m γt e a' b' ha hb
  cases γt
  obtain ⟨m⟩ := m
  exact pR_trans (pR_func ha (glue_amalg hA V g he hc s k a (K.trans ka kt) m))
    (pR_func (glue_amalg hA V g he hc t (K.trans kt k) a ka m) hb)

theorem glue_spec (s : K.P) (k : K.le s q) (m : V.C s k) :
    Rel A (g s k m) (fun t kt => glue hA V g he hc t (K.trans kt k)) := by
  refine Loc.unit fun t kt u ku => ?_
  have mu : V.C u (K.trans (K.trans ku kt) k) := V.mono s u k (K.trans ku kt) m
  have key := glKey V g he hc hA.separated s k m u (K.trans ku kt) mu
  have amu := glue_amalg hA V g he hc u (K.trans (K.trans ku kt) k) u (K.refl u) mu
  have amt := glue_amalg hA V g he hc t (K.trans kt k) u ku mu
  exact ⟨pR_trans (he s k m t kt u ku) (pR_trans key (pR_symm amu)),
    pR_trans amt (pR_symm key)⟩

end Gl

/-- The amalgamation and the cast of the base family of a sheaf over the terminal context: the amalgamation of the
sheaf at every stage, and the identity. -/
def Base.Amalg.ofSheaf (hA : A.IsSheaf) : Base.Amalg (Base.ofSheaf A) where
  gl := fun _ _ _ V g he hc => glue hA V g he hc
  gl_el := fun _ _ _ V g he hc => glue_el hA V g he hc
  gl_spec := fun _ _ _ V g he hc s k m => glue_spec hA V g he hc s k m
  cast := fun _ _ _ _ _ _ x _ => x
  cast_el := fun _ _ _ _ _ _ _ hx => hx
  cast_spec := fun _ _ _ _ _ _ _ hx => El.rel hx

/-! ### The elements are the values of the type -/

/-- For a separated type, two elements are related exactly when their values at the stage are equal. -/
theorem Base.ofSheaf_r_iff (hs : A.Separated) {p p' : K.P} (t : (Base.ofSheaf A).T p) (t' : (Base.ofSheaf A).T p')
    (q : K.P) (h : K.le q p) (h' : K.le q p') (x : Sec.{v, v} ((Base.ofSheaf A).L t) q h)
    (y : Sec.{v, v} ((Base.ofSheaf A).L t') q h') (hx : Base.Strict.el t q h x) (hy : Base.Strict.el t' q h' y) :
    (Base.ofSheaf A).r t t' q h h' x y ↔ pR A (K.refl q) (x q (K.refl q)) (y q (K.refl q)) := by
  constructor
  · intro H
    refine hs q PUnit.unit (allSieve (relAt A x y)) H _ _ ?_
    intro s k Ss γ' r a' b' ha hb
    cases γ'
    have P : pR A (K.refl s) (x s k) (y s k) := (Ss s (K.refl s) s (K.refl s)).1
    exact pR_trans (pR_func ha (hx q (K.refl q) s k)) (pR_trans P (pR_func (hy q (K.refl q) s k) hb))
  · intro H
    have c : ∀ t (kt : K.le t q), pR A (K.refl t) (x t kt) (y t kt) := fun t kt =>
      pR_func (hx q (K.refl q) t kt) (pR_trans H (hy q (K.refl q) t kt))
    exact Loc.unit fun s k t kt =>
      ⟨pR_trans (hx s k t kt) (c t (K.trans kt k)), pR_trans (hy s k t kt) (pR_symm (c t (K.trans kt k)))⟩

/-- The raw element of the restrictions of a value. -/
def ofElem (A : Ty (unit K)) {q : K.P} (a : A.V q PUnit.unit) (s : K.P) (k : K.le s q) : A.V s PUnit.unit :=
  A.res (h := k) (γ := PUnit.unit) (γ' := PUnit.unit) trivial a

/-- The restrictions of a value form an element. -/
theorem Base.ofSheaf_el_ofElem {p : K.P} (t : (Base.ofSheaf A).T p) (q : K.P) (h : K.le q p)
    (a : A.V q PUnit.unit) : Base.Strict.el (Bs := Base.ofSheaf A) t q h (ofElem A a) :=
  fun _ k _ kt =>
    pR_trans (A.res_R (h := kt) (γ := PUnit.unit) (γ' := PUnit.unit) trivial _)
      (pR_func
        (pR_trans (A.res_R (h := k) (γ := PUnit.unit) (γ' := PUnit.unit) trivial a)
          (A.res_R (h := kt) (γ := PUnit.unit) (γ' := PUnit.unit) trivial _))
        (A.res_R (h := K.trans kt k) (γ := PUnit.unit) (γ' := PUnit.unit) trivial a))

omit [Topology K] in
/-- The value at the stage of the restrictions of a value is that value. -/
theorem ofElem_refl {q : K.P} (a : A.V q PUnit.unit) : pR A (K.refl q) a (ofElem A a q (K.refl q)) :=
  A.res_R (h := K.refl q) (γ := PUnit.unit) (γ' := PUnit.unit) trivial a

/-- For a separated type, an element is related to the restrictions of its value at the stage: an element is
determined by that value. -/
theorem Base.ofSheaf_r_ofElem (hs : A.Separated) {p : K.P} (t : (Base.ofSheaf A).T p) (q : K.P) (h : K.le q p)
    (x : Sec.{v, v} ((Base.ofSheaf A).L t) q h) (hx : Base.Strict.el t q h x) :
    (Base.ofSheaf A).r t t q h h x (ofElem A (x q (K.refl q))) :=
  (Base.ofSheaf_r_iff hs t t q h h x (ofElem A (x q (K.refl q))) hx
    (Base.ofSheaf_el_ofElem t q h (x q (K.refl q)))).mpr (ofElem_refl (x q (K.refl q)))

end Closed

/-! ## A type over a context -/

section Over

variable {Γ : Ctx K}

omit [Topology K] in
/-- The edge between two chosen restrictions of an element of a context. -/
theorem resE (Γ : Ctx K) {p s t : K.P} (k : K.le s p) (kt : K.le t s) (k' : K.le t p) (γ : Γ.V p) :
    Γ.R kt (Γ.res k γ) (Γ.res k' γ) :=
  Ctx.res_edge Γ k kt k' (Γ.res_R k γ) (Γ.res_R k' γ)

/-- The raw elements of a type over `γ` at the stage `q`: a value over the chosen restriction of `γ` at every stage
below `q`. -/
abbrev CSec (A : Ty Γ) {p : K.P} (γ : Γ.V p) {q : K.P} (h : K.le q p) : Type v :=
  ∀ s (k : K.le s q), A.V s (Γ.res (K.trans k h) γ)

/-- The chosen restrictions of two elements of a context are equal at a stage below `q`. -/
abbrev eqAt (Γ : Ctx K) {p p' : K.P} (γ : Γ.V p) (γ' : Γ.V p') {q : K.P} (h : K.le q p) (h' : K.le q p') (s : K.P)
    (k : K.le s q) : Prop :=
  Γ.R (K.refl s) (Γ.res (K.trans k h) γ) (Γ.res (K.trans k h') γ')

/-- The equality of two elements of a context at a stage: their chosen restrictions are equal on a cover. -/
def CEq (Γ : Ctx K) {p p' : K.P} (γ : Γ.V p) (γ' : Γ.V p') {q : K.P} (h : K.le q p) (h' : K.le q p') : Prop :=
  Loc q (eqAt Γ γ γ' h h')

variable (A : Ty Γ)

/-- The relation of two raw elements at a stage below `q`: the value of each restricts to the value of the other at
every later stage, along every edge between the chosen restrictions of the two elements of the context. -/
abbrev crelAt {p p' : K.P} (γ : Γ.V p) (γ' : Γ.V p') {q : K.P} (h : K.le q p) (h' : K.le q p') (x : CSec A γ h)
    (y : CSec A γ' h') (s : K.P) (k : K.le s q) : Prop :=
  ∀ t (kt : K.le t s),
    (∀ E : Γ.R kt (Γ.res (K.trans k h) γ) (Γ.res (K.trans (K.trans kt k) h') γ'),
      A.R E (x s k) (y t (K.trans kt k))) ∧
    (∀ E : Γ.R kt (Γ.res (K.trans k h') γ') (Γ.res (K.trans (K.trans kt k) h) γ),
      A.R E (y s k) (x t (K.trans kt k)))

/-- The relation of two raw elements along the edges: `crelAt` on a cover. It holds for all raw elements over two
elements of the context with no edge between their restrictions; the relation of the base family `Base.ofSheafCtx`
is its conjunction with the equality `CEq` of the two elements of the context. -/
def CRel {p p' : K.P} (γ : Γ.V p) (γ' : Γ.V p') {q : K.P} (h : K.le q p) (h' : K.le q p') (x : CSec A γ h)
    (y : CSec A γ' h') : Prop :=
  Loc q (crelAt A γ γ' h h' x y)

/-- The elements: the raw elements whose value at a stage restricts to the value at every later stage. -/
def CEl {p : K.P} (γ : Γ.V p) {q : K.P} (h : K.le q p) (x : CSec A γ h) : Prop :=
  ∀ s (k : K.le s q) t (kt : K.le t s)
    (E : Γ.R kt (Γ.res (K.trans k h) γ) (Γ.res (K.trans (K.trans kt k) h) γ)), A.R E (x s k) (x t (K.trans kt k))

section Laws

variable {A} {p p' p'' : K.P} {γ : Γ.V p} {γ' : Γ.V p'} {γ'' : Γ.V p''} {q : K.P} {h : K.le q p} {h' : K.le q p'}
  {h'' : K.le q p''}

theorem CEq.refl (γ : Γ.V p) (h : K.le q p) : CEq Γ γ γ h h :=
  Loc.unit fun s _ => Γ.R_refl s _

theorem CEq.mono (H : CEq Γ γ γ' h h') (s : K.P) (k : K.le s q) : CEq Γ γ γ' (K.trans k h) (K.trans k h') :=
  Loc.res (G := eqAt Γ γ γ' h h') H s k

theorem CEq.loc (H : Loc q (fun _ k => CEq Γ γ γ' (K.trans k h) (K.trans k h'))) : CEq Γ γ γ' h h' :=
  Loc.join (G := eqAt Γ γ γ' h h') H

theorem CEq.symm (H : CEq Γ γ γ' h h') : CEq Γ γ' γ h' h :=
  Loc.mono (G := eqAt Γ γ γ' h h') (fun _ _ H => Γ.R_symm H) H

theorem CEq.eucl (H : CEq Γ γ γ' h h') (H' : CEq Γ γ γ'' h h'') : CEq Γ γ' γ'' h' h'' :=
  Loc.mono (G := fun s k => eqAt Γ γ γ' h h' s k ∧ eqAt Γ γ γ'' h h'' s k)
    (fun _ _ H => Γ.R_trans (Γ.R_symm H.1) H.2) (Loc.and H H')

theorem CEq.trans (H : CEq Γ γ γ' h h') (H' : CEq Γ γ' γ'' h' h'') : CEq Γ γ γ'' h h'' :=
  Loc.mono (G := fun s k => eqAt Γ γ γ' h h' s k ∧ eqAt Γ γ' γ'' h' h'' s k)
    (fun _ _ H => Γ.R_trans H.1 H.2) (Loc.and H H')

variable {x : CSec A γ h} {y : CSec A γ' h'} {z : CSec A γ'' h''}

theorem CRel.mono (H : CRel A γ γ' h h' x y) (s : K.P) (k : K.le s q) :
    CRel A γ γ' (K.trans k h) (K.trans k h') (fun t kt => x t (K.trans kt k)) (fun t kt => y t (K.trans kt k)) :=
  Loc.res (G := crelAt A γ γ' h h' x y) H s k

theorem CRel.loc
    (H : Loc q (fun _ k => CRel A γ γ' (K.trans k h) (K.trans k h') (fun t kt => x t (K.trans kt k))
      (fun t kt => y t (K.trans kt k)))) : CRel A γ γ' h h' x y :=
  Loc.join (G := crelAt A γ γ' h h' x y) H

theorem CRel.symm (H : CRel A γ γ' h h' x y) : CRel A γ' γ h' h y x :=
  Loc.mono (G := crelAt A γ γ' h h' x y) (fun _ _ H t kt => ⟨(H t kt).2, (H t kt).1⟩) H

theorem CRel.eucl (E : CEq Γ γ γ' h h') (E' : CEq Γ γ γ'' h h'') (H : CRel A γ γ' h h' x y)
    (H' : CRel A γ γ'' h h'' x z) : CRel A γ' γ'' h' h'' y z := by
  refine Loc.mono (G := fun s k => (eqAt Γ γ γ' h h' s k ∧ eqAt Γ γ γ'' h h'' s k) ∧
    (crelAt A γ γ' h h' x y s k ∧ crelAt A γ γ'' h h'' x z s k)) ?_ (Loc.and (Loc.and E E') (Loc.and H H'))
  intro s k G t kt
  obtain ⟨⟨e, e'⟩, r, r'⟩ := G
  constructor
  · intro F
    exact A.R_trans ((r s (K.refl s)).2 (Γ.R_symm e)) ((r' t kt).1 (Γ.R_trans e F))
  · intro F
    exact A.R_trans ((r' s (K.refl s)).2 (Γ.R_symm e')) ((r t kt).1 (Γ.R_trans e' F))

theorem CRel.trans (E : CEq Γ γ γ' h h') (E' : CEq Γ γ' γ'' h' h'') (H : CRel A γ γ' h h' x y)
    (H' : CRel A γ' γ'' h' h'' y z) : CRel A γ γ'' h h'' x z := by
  refine Loc.mono (G := fun s k => (eqAt Γ γ γ' h h' s k ∧ eqAt Γ γ' γ'' h' h'' s k) ∧
    (crelAt A γ γ' h h' x y s k ∧ crelAt A γ' γ'' h' h'' y z s k)) ?_ (Loc.and (Loc.and E E') (Loc.and H H'))
  intro s k G t kt
  obtain ⟨⟨e, e'⟩, r, r'⟩ := G
  constructor
  · intro F
    exact A.R_trans ((r s (K.refl s)).1 e) ((r' t kt).1 (Γ.R_trans (Γ.R_symm e) F))
  · intro F
    exact A.R_trans ((r' s (K.refl s)).2 (Γ.R_symm e')) ((r t kt).2 (Γ.R_trans e' F))

theorem CEl.rel (H : CEl A γ h x) : CRel A γ γ h h x x :=
  Loc.unit fun s k t kt => ⟨fun F => H s k t kt F, fun F => H s k t kt F⟩

end Laws

/-- The base family of a type over a context: the base codes at a stage are the elements of the context, and the
local values of `γ` at a later stage are the values of the type over the chosen restriction of `γ`. Two base codes
are equal at a stage when their chosen restrictions are equal on a cover. Two raw elements are related when the
base codes are equal and, on a cover, the value of each restricts to the value of the other along every edge. So
related elements have equal codes (`Base.ofSheafCtx_r_e`); without the first component the relation would hold for
all raw elements over two elements of the context with no edge between their restrictions. -/
def Base.ofSheafCtx : Base.{v, v} K where
  T := fun p => Γ.V p
  L := fun γ q h => A.V q (Γ.res h γ)
  r := fun γ γ' _ h h' x y => CEq Γ γ γ' h h' ∧ CRel A γ γ' h h' x y
  e := fun γ γ' _ h h' => CEq Γ γ γ' h h'
  r_mono := fun H s k => ⟨CEq.mono H.1 s k, CRel.mono H.2 s k⟩
  r_loc := fun H => ⟨CEq.loc (Loc.mono (fun _ _ G => G.1) H), CRel.loc (Loc.mono (fun _ _ G => G.2) H)⟩
  e_mono := fun H s k => CEq.mono H s k
  e_loc := fun H => CEq.loc H
  r_symm := fun H => ⟨CEq.symm H.1, CRel.symm H.2⟩
  e_symm := fun H => CEq.symm H
  eE := fun H H' => CEq.eucl H H'
  eT := fun H H' => CEq.trans H H'
  rE := fun E E' H H' => ⟨CEq.eucl E E', CRel.eucl E E' H.2 H'.2⟩
  rT := fun E E' H H' => ⟨CEq.trans E E', CRel.trans E E' H.2 H'.2⟩

variable {A} in
/-- Related raw elements of two base codes: the codes are equal. -/
theorem Base.ofSheafCtx_r_e {p p' : K.P} (γ : Γ.V p) (γ' : Γ.V p') (q : K.P) (h : K.le q p) (h' : K.le q p')
    (x : Sec.{v, v} ((Base.ofSheafCtx A).L γ) q h) (y : Sec.{v, v} ((Base.ofSheafCtx A).L γ') q h')
    (H : (Base.ofSheafCtx A).r γ γ' q h h' x y) : (Base.ofSheafCtx A).e γ γ' q h h' :=
  H.1

variable {A} in
/-- The relation of the base family of a type over a context: the equality of the base codes and the relation along
the edges. -/
theorem Base.ofSheafCtx_r_def {p p' : K.P} (γ : Γ.V p) (γ' : Γ.V p') (q : K.P) (h : K.le q p) (h' : K.le q p')
    (x : Sec.{v, v} ((Base.ofSheafCtx A).L γ) q h) (y : Sec.{v, v} ((Base.ofSheafCtx A).L γ') q h') :
    (Base.ofSheafCtx A).r γ γ' q h h' x y ↔ CEq Γ γ γ' h h' ∧ CRel A γ γ' h h' x y :=
  Iff.rfl

/-- The elements of the base family of a type over a context. -/
instance Base.ofSheafCtxStrict : Base.Strict (Base.ofSheafCtx A) where
  el := fun γ _ h x => CEl A γ h x
  el_mono := fun H _ k s' k' t kt F => H s' (K.trans k' k) t kt F
  el_rel := fun {_ γ _ h _} H => ⟨CEq.refl γ h, CEl.rel H⟩

variable {A}

/-! ### The amalgamation -/

section Gl

variable (hA : A.IsSheaf) {p : K.P} (γ : Γ.V p) {q : K.P} (h : K.le q p) (V : Cover K q)
  (g : ∀ s (k : K.le s q), V.C s k → CSec A γ (K.trans k h))
  (he : ∀ s k m, CEl A γ (K.trans k h) (g s k m))
  (hc : ∀ s (k : K.le s q) (m : V.C s k) t' (kt : K.le t' s) (m' : V.C t' (K.trans kt k)),
    CRel A γ γ (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h)) (fun u ku => g s k m u (K.trans ku kt))
      (g t' (K.trans kt k) m'))

include he hc in
/-- The value of a member of a compatible family at a later member is the value of that member at its own stage. -/
theorem cglKey (hs : A.Separated) (s : K.P) (k : K.le s q) (m : V.C s k) (a : K.P) (ka : K.le a s)
    (m' : V.C a (K.trans ka k))
    (E : Γ.R (K.refl a) (Γ.res (K.trans ka (K.trans k h)) γ)
      (Γ.res (K.trans (K.refl a) (K.trans (K.trans ka k) h)) γ)) :
    A.R E (g s k m a ka) (g a (K.trans ka k) m' a (K.refl a)) := by
  refine hs.R_of E (allSieve _) (hc s k m a ka m') ?_
  intro b kb Sb γt e a' b' ha hb
  have P := (Sb b (K.refl b) b (K.refl b)).1 (Γ.R_refl b _)
  have h1 := he s k m a ka b kb (resE Γ _ kb _ γ)
  have h2 := he a (K.trans ka k) m' a (K.refl a) b kb (resE Γ _ kb _ γ)
  exact A.R_trans (A.R_func ha h1) (A.R_trans P (A.R_func h2 hb))

/-- The family of the values of the members below a stage, at their own stages. -/
def cglFam (s : K.P) (k : K.le s q) : Fam A (Γ.res (K.trans k h) γ) (Cover.res k V) :=
  fun u ku m _ r =>
    A.res (Γ.R_func (Γ.res_R (K.trans ku (K.trans k h)) γ) (Γ.R_trans (Γ.res_R (K.trans k h) γ) r))
      (g u (K.trans ku k) m u (K.refl u))

include he hc in
theorem cglFam_compat (hs : A.Separated) (s : K.P) (k : K.le s q) : Fam.Compat (cglFam γ h V g s k) := by
  intro u w h₁ h₂ m m' γ₁ γ₂ r r'
  exact A.R_trans (A.R_trans (A.R_trans (A.R_symm (A.res_R _ _))
    (he u (K.trans h₁ k) m u (K.refl u) w h₂ (resE Γ _ h₂ _ γ)))
    (cglKey γ h V g he hc hs u (K.trans h₁ k) m w h₂ m' (Γ.R_refl w _))) (A.res_R _ _)

/-- The amalgamation of a compatible family of elements: at every stage, the amalgamation in the sheaf of the values
of the members below the stage. -/
def cglue : CSec A γ h :=
  fun s k => hA.glue s (Γ.res (K.trans k h) γ) (Cover.res k V) (cglFam γ h V g s k)
    (cglFam_compat γ h V g he hc hA.separated s k)

/-- The amalgamation at a stage restricts to the value of every member below it. -/
theorem cglue_amalg (s : K.P) (k : K.le s q) (u : K.P) (ku : K.le u s) (m : V.C u (K.trans ku k))
    (E : Γ.R ku (Γ.res (K.trans k h) γ) (Γ.res (K.trans (K.refl u) (K.trans (K.trans ku k) h)) γ)) :
    A.R E (cglue hA γ h V g he hc s k) (g u (K.trans ku k) m u (K.refl u)) := by
  have am := hA.glue_amalg s (Γ.res (K.trans k h) γ) (Cover.res k V) (cglFam γ h V g s k)
    (cglFam_compat γ h V g he hc hA.separated s k) u ku m _ E
  exact A.R_trans am (A.R_symm (A.res_R
    (Γ.R_func (Γ.res_R (K.trans ku (K.trans k h)) γ) (Γ.R_trans (Γ.res_R (K.trans k h) γ) E))
    (g u (K.trans ku k) m u (K.refl u))))

theorem cglue_el : CEl A γ h (cglue hA γ h V g he hc) := by
  intro s k t kt E
  refine hA.separated.R_of E (Cover.res (K.trans kt k) V).sieve (Cover.sieve_dense _) ?_
  intro a ka m γt e a' b' ha hb
  obtain ⟨m⟩ := m
  have aq := hA.glue_amalg s (Γ.res (K.trans k h) γ) (Cover.res k V) (cglFam γ h V g s k)
    (cglFam_compat γ h V g he hc hA.separated s k) a (K.trans ka kt) m γt (Γ.R_trans E e)
  have at' := hA.glue_amalg t (Γ.res (K.trans (K.trans kt k) h) γ) (Cover.res (K.trans kt k) V)
    (cglFam γ h V g t (K.trans kt k)) (cglFam_compat γ h V g he hc hA.separated t (K.trans kt k)) a ka m γt e
  exact A.R_trans (A.R_func ha aq) (A.R_func at' hb)

theorem cglue_spec (s : K.P) (k : K.le s q) (m : V.C s k) :
    CRel A γ γ (K.trans k h) (K.trans k h) (g s k m) (fun t kt => cglue hA γ h V g he hc t (K.trans kt k)) := by
  refine Loc.unit fun t kt u ku => ?_
  have mu : V.C u (K.trans (K.trans ku kt) k) := V.mono s u k (K.trans ku kt) m
  have key := cglKey γ h V g he hc hA.separated s k m u (K.trans ku kt) mu (Γ.R_refl u _)
  have amu := cglue_amalg hA γ h V g he hc u (K.trans (K.trans ku kt) k) u (K.refl u) mu (Γ.R_refl u _)
  constructor
  · intro F
    exact A.R_trans (he s k m t kt u ku F) (A.R_trans key (A.R_symm amu))
  · intro F
    exact A.R_trans (cglue_amalg hA γ h V g he hc t (K.trans kt k) u ku mu F) (A.R_symm key)

end Gl

/-! ### The cast -/

section Cast

variable (hA : A.IsSheaf) {p p' : K.P} (γ : Γ.V p) (γ' : Γ.V p') {q : K.P} (h : K.le q p) (h' : K.le q p')
  (E : CEq Γ γ γ' h h') (x : CSec A γ h) (hx : CEl A γ h x)

/-- The cover of a stage `s` below `q` by the stages below which the chosen restrictions of two equal elements of
the context are equal. -/
def castCover (s : K.P) (k : K.le s q) : Cover K s :=
  Loc.toCover (Loc.res (G := eqAt Γ γ γ' h h') E s k)

/-- The family of the restrictions of the values of an element along the equalities of the contexts. -/
def castFam (s : K.P) (k : K.le s q) : Fam A (Γ.res (K.trans k h') γ') (castCover γ γ' h h' E s k) :=
  fun u ku m _ r =>
    A.res (Γ.R_trans (m.2 u (K.refl u))
      (Γ.R_func (Γ.res_R (K.trans ku (K.trans k h')) γ') (Γ.R_trans (Γ.res_R (K.trans k h') γ') r)))
      (x u (K.trans ku k))

include hx in
theorem castFam_compat (s : K.P) (k : K.le s q) : Fam.Compat (castFam γ γ' h h' E x s k) := by
  intro u w h₁ h₂ m m' γ₁ γ₂ r r'
  exact A.R_trans (A.R_trans (A.R_symm (A.res_R _ _)) (hx u (K.trans h₁ k) w h₂ (resE Γ _ h₂ _ γ)))
    (A.res_R _ _)

/-- The cast of an element along an equality of elements of the context: at every stage, the amalgamation in the
sheaf of the restrictions of its values along the equalities. -/
def ccast : CSec A γ' h' :=
  fun s k => hA.glue s (Γ.res (K.trans k h') γ') (castCover γ γ' h h' E s k) (castFam γ γ' h h' E x s k)
    (castFam_compat γ γ' h h' E x hx s k)

/-- The cast at a stage restricts to the value of the element at every stage of the cover below it. -/
theorem ccast_amalg (s : K.P) (k : K.le s q) (u : K.P) (ku : K.le u s)
    (mu : ∀ t' (kt' : K.le t' u), eqAt Γ γ γ' h h' t' (K.trans (K.trans kt' ku) k))
    (F : Γ.R ku (Γ.res (K.trans k h') γ') (Γ.res (K.trans (K.trans ku k) h) γ)) :
    A.R F (ccast hA γ γ' h h' E x hx s k) (x u (K.trans ku k)) := by
  have am := hA.glue_amalg s (Γ.res (K.trans k h') γ') (castCover γ γ' h h' E s k) (castFam γ γ' h h' E x s k)
    (castFam_compat γ γ' h h' E x hx s k) u ku ⟨Wit.leaf, mu⟩ (Γ.res (K.trans ku (K.trans k h')) γ')
    (resE Γ _ ku _ γ')
  exact A.R_trans am (A.R_symm (A.res_R (Γ.R_trans (mu u (K.refl u))
    (Γ.R_func (Γ.res_R (K.trans ku (K.trans k h')) γ')
      (Γ.R_trans (Γ.res_R (K.trans k h') γ') (resE Γ _ ku _ γ')))) (x u (K.trans ku k))))

theorem ccast_el : CEl A γ' h' (ccast hA γ γ' h h' E x hx) := by
  intro s k t kt F
  refine hA.separated.R_of F (allSieve _) (Loc.res (G := eqAt Γ γ γ' h h') E t (K.trans kt k)) ?_
  intro a ka Sa γt e a' b' ha hb
  have F₂ : Γ.R ka (Γ.res (K.trans (K.trans kt k) h') γ') (Γ.res (K.trans (K.trans ka (K.trans kt k)) h) γ) :=
    Γ.R_trans (resE Γ _ ka (K.trans (K.trans ka (K.trans kt k)) h') γ') (Γ.R_symm (Sa a (K.refl a)))
  have at' := ccast_amalg hA γ γ' h h' E x hx t (K.trans kt k) a ka Sa F₂
  have aq := ccast_amalg hA γ γ' h h' E x hx s k a (K.trans ka kt) Sa (Γ.R_trans F F₂)
  exact A.R_trans (A.R_func ha aq) (A.R_func at' hb)

theorem ccast_spec : CRel A γ γ' h h' x (ccast hA γ γ' h h' E x hx) := by
  refine Loc.unit fun s k t kt => ⟨fun F => ?_, fun F => ?_⟩
  · refine hA.separated.R_of F (allSieve _) (Loc.res (G := eqAt Γ γ γ' h h') E t (K.trans kt k)) ?_
    intro a ka Sa γt e a' b' ha hb
    have F₂ : Γ.R ka (Γ.res (K.trans (K.trans kt k) h') γ') (Γ.res (K.trans (K.trans ka (K.trans kt k)) h) γ) :=
      Γ.R_trans (resE Γ _ ka (K.trans (K.trans ka (K.trans kt k)) h') γ') (Γ.R_symm (Sa a (K.refl a)))
    have at' := ccast_amalg hA γ γ' h h' E x hx t (K.trans kt k) a ka Sa F₂
    have hxa := hx s k a (K.trans ka kt) (resE Γ _ (K.trans ka kt) _ γ)
    exact A.R_trans (A.R_func ha hxa) (A.R_func at' hb)
  · refine hA.separated.R_of F (allSieve _) (Loc.res (G := eqAt Γ γ γ' h h') E t (K.trans kt k)) ?_
    intro a ka Sa γt e a' b' ha hb
    have aq := ccast_amalg hA γ γ' h h' E x hx s k a (K.trans ka kt) Sa
      (Γ.R_trans F (resE Γ _ ka (K.trans (K.trans (K.trans ka kt) k) h) γ))
    have hxa := hx t (K.trans kt k) a ka (resE Γ _ ka _ γ)
    exact A.R_trans (A.R_func ha aq) (A.R_func hxa hb)

end Cast

/-- The amalgamation and the cast of the base family of a sheaf over a context: the amalgamation of the sheaf at
every stage, and the amalgamation of the restrictions along the equalities of the elements of the context. -/
def Base.Amalg.ofSheafCtx (hA : A.IsSheaf) : Base.Amalg (Base.ofSheafCtx A) where
  gl := fun γ _ h V g he hc => cglue hA γ h V g he (fun s k m t' kt m' => (hc s k m t' kt m').2)
  gl_el := fun γ _ h V g he hc => cglue_el hA γ h V g he (fun s k m t' kt m' => (hc s k m t' kt m').2)
  gl_spec := fun γ _ h V g he hc s k m =>
    ⟨CEq.refl γ (K.trans k h), cglue_spec hA γ h V g he (fun s k m t' kt m' => (hc s k m t' kt m').2) s k m⟩
  cast := fun γ γ' _ h h' E x hx => ccast hA γ γ' h h' E x hx
  cast_el := fun γ γ' _ h h' E x hx => ccast_el hA γ γ' h h' E x hx
  cast_spec := fun γ γ' _ h h' E x hx => ⟨E, ccast_spec hA γ γ' h h' E x hx⟩

end Over

end Sheaf.Glue
