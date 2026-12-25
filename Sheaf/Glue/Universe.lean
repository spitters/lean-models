/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.Cast

/-!
# The universe of sheaves with gluing is a base family of the next level

Over a preorder with a topology, `Sheaf/Glue/Code.lean` defines the codes with gluing over a family `Base` of base
types, and `Sheaf/Glue/Cast.lean` the codes of the universe (`Cd.Ok`), their elements, amalgamations and casts.

* `Base.next Bs`: the base family of the next level. Its base codes are the universe (`NT.univ`) and the codes of the
  universe of `Bs` (`NT.el c`). The elements of the universe at a stage are the sections of codes of the universe,
  related when their codes are equal on a cover (`UR`); the elements of `NT.el c` are the elements of `c`. So the
  universe has a code (`univCode`) and every code of the lower level has a code of the next level (`elCode`), with
  the same equality and the same elements (`eq_elCode`, `rel_elCode`, `el_elCode`, `rel_univCode`, `el_univCode`, by
  unfolding).
* `amalg`: the amalgamation of a compatible family of elements of the universe over a cover is given by the former
  `glue` (`amalg_spec`, `amalg_el`). The relations constrain a section only on a cover, so the member of the family
  at a stage of the cover is not used at that stage itself: the glued code is over the cover of the stages `u` below
  a member `u₀` at which that member is coherent (`vcover`), with the code of the member at `u`.
* `Cd.eq_glue_right_of`: a code of the universe that is equal to every code of a family is equal to the glued code.
* `Base.Amalg.next`: the base family of the next level has the amalgamation and the cast of its base codes when the
  given family has them: for the universe the amalgamation is `amalg` and the cast is the identity, for the code of
  a code they are the amalgamation and the cast of that code. So the construction iterates (`Level`, `Level.next`).
* `Base.unit`: the base family with one base code, with examples of glued codes, of a product of glued codes and of
  their casts, in two levels.
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K]

namespace Cd

variable {Bs : Base.{v, u} K} [Base.Strict Bs]

/-- A code of the universe that is equal to every code of a family is equal to the glued code of the family: gluing
is unique. For a glued code `a` this uses the coherence of its family at every stage. -/
theorem eq_glue_right_of {p : K.P} {L : ∀ q, K.le q p → Type (max v u)} (a : Cd Bs p L) :
    Ok a → ∀ {p' : K.P} (C : Cover K p') {L' : ∀ q (h : K.le q p'), C.C q h → ∀ s, K.le s q → Type (max v u)}
      (φ : ∀ q (h : K.le q p') (m : C.C q h), Cd Bs q (L' q h m)) (q : K.P) (h : K.le q p) (h' : K.le q p'),
      (∀ s (k : K.le s q) (m : C.C s (K.trans k h')), eq a (φ s _ m) s (K.trans k h) (K.refl s)) →
      eq a (glue C φ) q h h' := by
  induction a with
  | base t => exact fun _ _ _ _ _ _ _ _ H => Loc.unit fun s k m => H s k m
  | pi D a b _ _ => exact fun _ _ _ _ _ _ _ _ H => Loc.unit fun s k m => H s k m
  | sigma D a b _ _ => exact fun _ _ _ _ _ _ _ _ H => Loc.unit fun s k m => H s k m
  | prf G => exact fun _ _ _ _ _ _ _ _ H => Loc.unit fun s k m => H s k m
  | w D a b E _ _ => exact fun _ _ _ _ _ _ _ _ H => Loc.unit fun s k m => H s k m
  | quot D a R _ => exact fun _ _ _ _ _ _ _ _ H => Loc.unit fun s k m => H s k m
  | @glue p₀ C₀ L₀ χ ih =>
    intro o p' C L' φ q h h' H
    have L1 : ∀ {p'' : K.P} {L'' : ∀ q, K.le q p'' → Type (max v u)} (b : Cd Bs p'' L'') (q : K.P)
        (h : K.le q p₀) (h'' : K.le q p''), eq (glue C₀ χ) b q h h'' →
        Loc q (fun s k => ∀ m₀ : C₀.C s (K.trans k h), eq (χ s _ m₀) b s (K.refl s) (K.trans k h'')) := by
      intro p'' L'' b
      cases b with
      | base t => exact fun _ _ _ H => H
      | pi D a b => exact fun _ _ _ H => H
      | sigma D a b => exact fun _ _ _ H => H
      | prf G => exact fun _ _ _ H => H
      | w D a b E => exact fun _ _ _ H => H
      | quot D a R => exact fun _ _ _ H => H
      | glue C' ψ =>
        exact fun q h h'' H => Loc.mono (fun s k Hs m₀ =>
          ih s _ m₀ (o.1 s _ m₀) C' ψ s (K.refl s) (K.trans k h'') fun t kt m' => (Hs t kt).1 m₀ m') H
    exact Loc.unit fun s k t kt =>
      ⟨fun m₀ m => eq_loc _ _ t kt (K.refl t) (Loc.mono (fun w kw Aw =>
          eq_trans (χ s _ m₀) (χ w _ (C₀.mono s w _ (K.trans kw kt) m₀)) (φ t _ m)
            (o.2 s _ m₀ w (K.trans kw kt) _) (Aw _))
          (L1 (φ t _ m) t _ (K.refl t) (H t (K.trans kt k) m))),
        fun m₀ m => eq_loc _ _ t (K.refl t) kt (Loc.mono (fun w kw Aw =>
          eq_trans (χ t _ m₀) (χ w _ (C₀.mono t w _ kw m₀)) (φ s _ m) (o.2 t _ m₀ w kw _) (Aw _))
          (Loc.res (L1 (φ s _ m) s _ (K.refl s) (H s k m)) t kt))⟩

end Cd

/-! ## The base family of the next level -/

variable (Bs : Base.{v, u} K) [Base.Strict Bs]

/-- A code of the universe at a stage. -/
structure UCode (p : K.P) : Type (max v u + 1) where
  /-- The types of the local values. -/
  L : ∀ q, K.le q p → Type (max v u)
  /-- The code. -/
  code : Cd Bs p L
  ok : code.Ok

/-- The base codes of the next level at a stage: the universe, and the codes of the universe. -/
inductive NT (p : K.P) : Type (max v u + 1) where
  /-- The universe. -/
  | univ : NT p
  /-- The decoding of a code of the universe. -/
  | el (c : UCode Bs p) : NT p

/-- A raw element of the universe at a stage: a code of the universe at every stage below. -/
abbrev USec (q : K.P) : Type (max v u + 1) := ∀ s, K.le s q → UCode Bs s

variable {Bs}

/-- The local values of the base codes of the next level. -/
def NT.L {p : K.P} : NT Bs p → ∀ q, K.le q p → Type (max v u + 1)
  | .univ, q, _ => UCode Bs q
  | .el c, q, h => ULift.{max v u + 1} (c.L q h)

/-- The relation of the elements of the universe: on a cover, the codes at a stage and at a later stage are equal,
in both directions. -/
def UR (q : K.P) (x y : USec Bs q) : Prop :=
  Loc q (fun s k => ∀ t (kt : K.le t s),
    Cd.eq (x s k).code (y t (K.trans kt k)).code t kt (K.refl t) ∧
    Cd.eq (x t (K.trans kt k)).code (y s k).code t (K.refl t) kt)

theorem UR.symm {q : K.P} {x y : USec Bs q} (R : UR q x y) : UR q y x :=
  Loc.mono (fun _ _ H t kt => ⟨Cd.eq_symm _ _ (H t kt).2, Cd.eq_symm _ _ (H t kt).1⟩) R

theorem UR.euclid {q : K.P} {x y z : USec Bs q} (R₁ : UR q x y) (R₂ : UR q x z) : UR q y z :=
  Loc.mono (fun s _ H t kt =>
    ⟨(Cd.laws (x t _).code (y s _).code (z t _).code).eqE t (K.refl t) kt (K.refl t)
        ((H s (K.refl s)).1 t kt).2 ((H t kt).2 t (K.refl t)).1,
      (Cd.laws (x t _).code (y t _).code (z s _).code).eqE t (K.refl t) (K.refl t) kt
        ((H t kt).1 t (K.refl t)).1 ((H s (K.refl s)).2 t kt).2⟩) (Loc.her (Loc.and R₁ R₂))

theorem UR.trans {q : K.P} {x y z : USec Bs q} (R₁ : UR q x y) (R₂ : UR q y z) : UR q x z :=
  Loc.mono (fun s _ H t kt =>
    ⟨Cd.eq_trans (x s _).code (y t _).code (z t _).code ((H s (K.refl s)).1 t kt).1
        ((H t kt).2 t (K.refl t)).1,
      Cd.eq_trans (x t _).code (y t _).code (z s _).code ((H t kt).1 t (K.refl t)).1
        ((H s (K.refl s)).2 t kt).2⟩) (Loc.her (Loc.and R₁ R₂))

/-- The relation of the elements of two base codes of the next level. -/
def NT.r {p p' : K.P} : (t : NT Bs p) → (t' : NT Bs p') → (q : K.P) → (h : K.le q p) → (h' : K.le q p') →
    Sec.{v, max v u + 1} t.L q h → Sec.{v, max v u + 1} t'.L q h' → Prop
  | .univ, .univ, q, _, _, x, y => UR q x y
  | .el c, .el c', q, h, h', x, y =>
    Cd.rel c.code c'.code q h h' (fun s k => (x s k).down) (fun s k => (y s k).down)
  | .univ, .el _, q, _, _, _, _ => Bot q
  | .el _, .univ, q, _, _, _, _ => Bot q

/-- The equality of two base codes of the next level. -/
def NT.e {p p' : K.P} : NT Bs p → NT Bs p' → (q : K.P) → K.le q p → K.le q p' → Prop
  | .univ, .univ, _, _, _ => True
  | .el c, .el c', q, h, h' => Cd.eq c.code c'.code q h h'
  | .univ, .el _, q, _, _ => Bot q
  | .el _, .univ, q, _, _ => Bot q

theorem NT.r_mono {p p' : K.P} (t : NT Bs p) (t' : NT Bs p') : ∀ (q : K.P) (h : K.le q p) (h' : K.le q p') x y,
    NT.r t t' q h h' x y → ∀ s (k : K.le s q), NT.r t t' s (K.trans k h) (K.trans k h') (rs x k) (rs y k) := by
  cases t <;> cases t' <;> intro q h h' x y H s k
  · exact Loc.res H s k
  · exact Loc.res H s k
  · exact Loc.res H s k
  · exact Cd.rel_mono _ _ q h h' _ _ H s k

theorem NT.r_loc {p p' : K.P} (t : NT Bs p) (t' : NT Bs p') : ∀ (q : K.P) (h : K.le q p) (h' : K.le q p') x y,
    Loc q (fun s k => NT.r t t' s (K.trans k h) (K.trans k h') (rs x k) (rs y k)) → NT.r t t' q h h' x y := by
  cases t <;> cases t' <;> intro q h h' x y H
  · exact Loc.join H
  · exact Loc.join H
  · exact Loc.join H
  · exact Cd.rel_loc _ _ q h h' _ _ H

theorem NT.e_mono {p p' : K.P} (t : NT Bs p) (t' : NT Bs p') : ∀ (q : K.P) (h : K.le q p) (h' : K.le q p'),
    NT.e t t' q h h' → ∀ s (k : K.le s q), NT.e t t' s (K.trans k h) (K.trans k h') := by
  cases t <;> cases t' <;> intro q h h' H s k
  · exact trivial
  · exact Loc.res H s k
  · exact Loc.res H s k
  · exact Cd.eq_mono _ _ q h h' H s k

theorem NT.e_loc {p p' : K.P} (t : NT Bs p) (t' : NT Bs p') : ∀ (q : K.P) (h : K.le q p) (h' : K.le q p'),
    Loc q (fun s k => NT.e t t' s (K.trans k h) (K.trans k h')) → NT.e t t' q h h' := by
  cases t <;> cases t' <;> intro q h h' H
  · exact trivial
  · exact Loc.join H
  · exact Loc.join H
  · exact Cd.eq_loc _ _ q h h' H

theorem NT.r_symm {p p' : K.P} (t : NT Bs p) (t' : NT Bs p') : ∀ (q : K.P) (h : K.le q p) (h' : K.le q p') x y,
    NT.r t t' q h h' x y → NT.r t' t q h' h y x := by
  cases t <;> cases t' <;> intro q h h' x y H
  · exact UR.symm H
  · exact H
  · exact H
  · exact Cd.rel_symm _ _ H

theorem NT.e_symm {p p' : K.P} (t : NT Bs p) (t' : NT Bs p') : ∀ (q : K.P) (h : K.le q p) (h' : K.le q p'),
    NT.e t t' q h h' → NT.e t' t q h' h := by
  cases t <;> cases t' <;> intro q h h' H
  · exact trivial
  · exact H
  · exact H
  · exact Cd.eq_symm _ _ H

theorem NT.eE {p p' p'' : K.P} (t : NT Bs p) (t' : NT Bs p') (t'' : NT Bs p'') :
    ∀ (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p''),
      NT.e t t' q h h' → NT.e t t'' q h h'' → NT.e t' t'' q h' h'' := by
  cases t <;> cases t' <;> cases t'' <;> intro q h h' h'' H₁ H₂ <;>
    first
    | exact trivial
    | exact H₁
    | exact H₂
    | exact Cd.eq_of_bot _ _ _ _ _ H₁
    | exact (Cd.laws _ _ _).eqE _ _ _ _ H₁ H₂

theorem NT.eT {p p' p'' : K.P} (t : NT Bs p) (t' : NT Bs p') (t'' : NT Bs p'') :
    ∀ (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p''),
      NT.e t t' q h h' → NT.e t' t'' q h' h'' → NT.e t t'' q h h'' := by
  cases t <;> cases t' <;> cases t'' <;> intro q h h' h'' H₁ H₂ <;>
    first
    | exact trivial
    | exact H₁
    | exact H₂
    | exact Cd.eq_of_bot _ _ _ _ _ H₁
    | exact (Cd.laws _ _ _).eqT _ _ _ _ H₁ H₂

theorem NT.rE {p p' p'' : K.P} (t : NT Bs p) (t' : NT Bs p') (t'' : NT Bs p'') :
    ∀ (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p'') x y z,
      NT.e t t' q h h' → NT.e t t'' q h h'' → NT.r t t' q h h' x y → NT.r t t'' q h h'' x z →
      NT.r t' t'' q h' h'' y z := by
  cases t <;> cases t' <;> cases t'' <;> intro q h h' h'' x y z E₁ E₂ R₁ R₂ <;>
    first
    | exact UR.euclid R₁ R₂
    | exact (Cd.laws _ _ _).relE _ _ _ _ _ _ _ E₁ E₂ R₁ R₂
    | exact E₁
    | exact E₂
    | exact Loc.mono (fun _ _ => False.elim) E₁
    | exact Cd.rel_of_bot _ _ _ _ _ _ _ E₁

theorem NT.rT {p p' p'' : K.P} (t : NT Bs p) (t' : NT Bs p') (t'' : NT Bs p'') :
    ∀ (q : K.P) (h : K.le q p) (h' : K.le q p') (h'' : K.le q p'') x y z,
      NT.e t t' q h h' → NT.e t' t'' q h' h'' → NT.r t t' q h h' x y → NT.r t' t'' q h' h'' y z →
      NT.r t t'' q h h'' x z := by
  cases t <;> cases t' <;> cases t'' <;> intro q h h' h'' x y z E₁ E₂ R₁ R₂ <;>
    first
    | exact UR.trans R₁ R₂
    | exact (Cd.laws _ _ _).relT _ _ _ _ _ _ _ E₁ E₂ R₁ R₂
    | exact E₁
    | exact E₂
    | exact Loc.mono (fun _ _ => False.elim) E₁
    | exact Cd.rel_of_bot _ _ _ _ _ _ _ E₁

variable (Bs)

/-- The base family of the next level: the universe of the codes over `Bs`, and the codes of that universe. -/
def Base.next : Base.{v, max v u + 1} K where
  T := NT Bs
  L := NT.L
  r := NT.r
  e := NT.e
  r_mono := NT.r_mono _ _ _ _ _ _ _
  r_loc := NT.r_loc _ _ _ _ _ _ _
  e_mono := NT.e_mono _ _ _ _ _
  e_loc := NT.e_loc _ _ _ _ _
  r_symm := NT.r_symm _ _ _ _ _ _ _
  e_symm := NT.e_symm _ _ _ _ _
  eE := NT.eE _ _ _ _ _ _ _
  eT := NT.eT _ _ _ _ _ _ _
  rE := NT.rE _ _ _ _ _ _ _ _ _ _
  rT := NT.rT _ _ _ _ _ _ _ _ _ _

/-- The code of the universe, in the next level. -/
def univCode (p : K.P) : Cd (Base.next Bs) p (NT.L (NT.univ : NT Bs p)) :=
  Cd.base (Bs := Base.next Bs) (NT.univ : NT Bs p)

variable {Bs}

/-- The code, in the next level, of a code of the universe. -/
def elCode {p : K.P} (c : UCode Bs p) : Cd (Base.next Bs) p (NT.L (NT.el c)) :=
  Cd.base (Bs := Base.next Bs) (NT.el c)

/-- The elements of the base codes of the next level. An element of the universe is a section of codes of the
universe whose codes at a stage and at a later stage are equal, at every stage; an element of the code of a code is
an element of the code. -/
def NT.elem {p : K.P} : (t : NT Bs p) → (q : K.P) → (h : K.le q p) → Sec.{v, max v u + 1} t.L q h → Prop
  | .univ, q, _, x => ∀ s (k : K.le s q) t (kt : K.le t s),
      Cd.eq (x s k).code (x t (K.trans kt k)).code t kt (K.refl t)
  | .el c, q, h, x => Cd.el c.code q h (fun s k => (x s k).down)

instance Base.nextStrict : Base.Strict (Base.next Bs) where
  el := NT.elem
  el_mono := fun {_ t _ _ _} H s k => by
    cases t with
    | univ => exact fun s' k' => H s' (K.trans k' k)
    | el c => exact Cd.el_mono c.code H s k
  el_rel := fun {_ t _ _ _} H => by
    cases t with
    | univ => exact Loc.unit fun s k t kt => ⟨H s k t kt, Cd.eq_symm _ _ (H s k t kt)⟩
    | el c => exact Cd.el_rel c.code H

theorem univCode_ok (p : K.P) : (univCode Bs p).Ok := fun _ _ => trivial

theorem elCode_ok {p : K.P} (c : UCode Bs p) : (elCode c).Ok := fun q h => Cd.ok_refl c.code c.ok q h

section Unfold

variable {p p' : K.P} {q : K.P} {h : K.le q p} {h' : K.le q p'}

/-- The codes of two codes of the universe are equal exactly when the codes are. -/
theorem eq_elCode (c : UCode Bs p) (c' : UCode Bs p') :
    Cd.eq (elCode c) (elCode c') q h h' ↔ Cd.eq c.code c'.code q h h' := Iff.rfl

/-- The elements of the code of a code of the universe are the elements of the code. -/
theorem rel_elCode (c : UCode Bs p) (c' : UCode Bs p') (x y) :
    Cd.rel (elCode c) (elCode c') q h h' x y ↔
      Cd.rel c.code c'.code q h h' (fun s k => (x s k).down) (fun s k => (y s k).down) := Iff.rfl

/-- The elements of the code of the universe are the sections of codes of the universe; they are related when their
codes are equal on a cover. -/
theorem rel_univCode (x y) :
    Cd.rel (univCode Bs p) (univCode Bs p') q h h' x y ↔ UR q x y := Iff.rfl

theorem eq_univCode : Cd.eq (univCode Bs p) (univCode Bs p') q h h' ↔ True := Iff.rfl

/-- The coherent elements of the code of a code of the universe are the coherent elements of the code. -/
theorem el_elCode (c : UCode Bs p) (x) :
    Cd.el (elCode c) q h x ↔ Cd.el c.code q h (fun s k => (x s k).down) := Iff.rfl

/-- The coherent elements of the code of the universe are the sections of codes of the universe that are coherent at
every stage. -/
theorem el_univCode (x) :
    Cd.el (univCode Bs p) q h x ↔ ∀ s (k : K.le s q) t (kt : K.le t s),
      Cd.eq (x s k).code (x t (K.trans kt k)).code t kt (K.refl t) := Iff.rfl

/-- The universe is equal to one of its codes only where the empty sieve covers. -/
theorem eq_univCode_elCode (c : UCode Bs p') : Cd.eq (univCode Bs p) (elCode c) q h h' ↔ Bot q := Iff.rfl

end Unfold

/-! ## The amalgamation of the universe is the former `glue` -/

/-- The code of the section `x` at `w` is equal to its codes at the stages below `w`. -/
def Coh {a : K.P} (x : USec Bs a) (w : K.P) (kw : K.le w a) : Prop :=
  ∀ z (kz : K.le z w), Cd.eq (x w kw).code (x z (K.trans kz kw)).code z kz (K.refl z)

/-- Two sections that are related to a third one at `u` have equal codes on a cover of `u`. -/
theorem UR.link {u : K.P} {xa xb x₂ : USec Bs u} (A : UR u xa x₂) (B : UR u xb x₂) :
    Loc u (fun z kz => Cd.eq (xa z kz).code (xb z kz).code z (K.refl z) (K.refl z)) :=
  Loc.mono (fun z _ H => Cd.eq_trans (xa z _).code (x₂ z _).code (xb z _).code ((H.1 z (K.refl z)).1)
    (Cd.eq_symm _ _ (H.2 z (K.refl z)).1)) (Loc.and A B)

/-- Two sections, coherent at `w` and at `w'`, whose codes are equal on a cover of a stage `u` below both, have
equal codes at `w` and `w'`, at `u`: by the local character of the equality of codes. -/
theorem eq_of_coh {a a' : K.P} {x : USec Bs a} {x' : USec Bs a'} {w w' u : K.P} {kw : K.le w a}
    {kw' : K.le w' a'} (ku : K.le u w) (ku' : K.le u w') (c : Coh x w kw) (c' : Coh x' w' kw')
    (H : Loc u (fun z kz => Cd.eq (x z (K.trans (K.trans kz ku) kw)).code
      (x' z (K.trans (K.trans kz ku') kw')).code z (K.refl z) (K.refl z))) :
    Cd.eq (x w kw).code (x' w' kw').code u ku ku' :=
  Cd.eq_loc _ _ u ku ku' (Loc.mono (fun z kz Hz =>
    Cd.eq_trans (x w kw).code (x z _).code (x' w' kw').code (c z (K.trans kz ku))
      (Cd.eq_trans (x z _).code (x' z _).code (x' w' kw').code Hz
        (Cd.eq_symm _ _ (c' z (K.trans kz ku'))))) H)

section Amalg

variable {q : K.P} (C : Cover K q) (g : ∀ s (k : K.le s q), C.C s k → USec Bs s)

/-- A family of elements of the universe over a cover is compatible. -/
def Compat : Prop :=
  ∀ s (k : K.le s q) (m : C.C s k) t (kt : K.le t s) (m' : C.C t (K.trans kt k)),
    UR t (fun z kz => g s k m z (K.trans kz kt)) (g t (K.trans kt k) m')

/-- The stage `u` is below the member `u₀`, `w₀` of the cover, and the element of the family there is coherent at
every stage below `u`. -/
structure Valid (u : K.P) (u₀ : K.P) (w₀ : Wit K) : Prop where
  le : K.le u u₀
  h₀ : K.le u₀ q
  hc : C.W u₀ h₀ w₀
  coh : ∀ w (kw : K.le w u), Coh (g u₀ h₀ ⟨w₀, hc⟩) w (K.trans kw le)

/-- The witnesses of the cover of the stages where a member of the family is coherent. -/
def VW (u : K.P) (_ : K.le u q) : Wit K → Prop
  | .node u₀ w₀ _ => Valid C g u u₀ w₀
  | .leaf => False

variable {C g}

/-- The cover of the stages where a member of the family is coherent. -/
def vcover (cp : Compat C g) : Cover K q where
  W := VW C g
  monoW := fun _ _ _ _ w _ => w
  monoW_spec := fun u u' k k' w m => by
    cases w with
    | leaf => exact m
    | node u₀ w₀ r => exact ⟨K.trans k' m.le, m.h₀, m.hc, fun w kw => m.coh w (K.trans kw k')⟩
  denseW := by
    refine Sieve.Dense.mono (Loc.of_cover (G := fun u k => Nonempty {w : Wit K // VW C g u k w}) C
      fun s k m => ?_) fun u _ H => H u (K.refl u)
    exact Loc.mono (fun t kt Ht => ⟨⟨.node s m.1 .leaf, ⟨kt, k, m.2, fun w kw z kz =>
      ((Ht w kw) z kz).1⟩⟩⟩) (Loc.her (cp s k m s (K.refl s) m))

/-- The code of a member of the cover. -/
def memCode (u : K.P) (k : K.le u q) : (w : Wit K) → VW C g u k w → UCode Bs u
  | .node u₀ w₀ _, m => g u₀ m.h₀ ⟨w₀, m.hc⟩ u m.le
  | .leaf, m => False.elim m

/-- A property of the codes of the members holds when it holds for the codes of the coherent elements of the
family. -/
theorem mem_ind {u : K.P} {k : K.le u q} (P : UCode Bs u → Prop)
    (H : ∀ u₀ (le : K.le u u₀) (h₀ : K.le u₀ q) (m₀ : C.C u₀ h₀),
      (∀ w (kw : K.le w u), Coh (g u₀ h₀ m₀) w (K.trans kw le)) → P (g u₀ h₀ m₀ u le)) :
    ∀ (w : Wit K) (m : VW C g u k w), P (memCode u k w m)
  | .node u₀ w₀ _, m => H u₀ m.le m.h₀ ⟨w₀, m.hc⟩ m.coh
  | .leaf, m => False.elim m

/-- The code of a coherent element of the family is equal, below, to the code of every member. -/
theorem eq_mem (cp : Compat C g) {a : K.P} (ka : K.le a q) (ma : C.C a ka) {w : K.P} (kw : K.le w a)
    (cw : Coh (g a ka ma) w kw) {u : K.P} (ku : K.le u w) (k : K.le u q) (μ : Wit K) (m : VW C g u k μ) :
    Cd.eq (g a ka ma w kw).code (memCode u k μ m).code u ku (K.refl u) :=
  mem_ind (P := fun c => Cd.eq (g a ka ma w kw).code c.code u ku (K.refl u))
    (fun u₀ le h₀ m₀ hc =>
      eq_of_coh (x := g a ka ma) (x' := g u₀ h₀ m₀) ku (K.refl u) cw (hc u (K.refl u))
        (UR.link (x₂ := g u k (C.mono u₀ u h₀ le m₀))
          (cp a ka ma u (K.trans ku kw) _) (cp u₀ h₀ m₀ u le _))) μ m

/-- The codes of the members are coherent at every stage. -/
theorem mem_coh (cp : Compat C g) {u : K.P} (k : K.le u q) (μ : Wit K) (m : VW C g u k μ) {u' : K.P}
    (k' : K.le u' u) (μ' : Wit K) (m' : VW C g u' (K.trans k' k) μ') :
    Cd.eq (memCode u k μ m).code (memCode u' _ μ' m').code u' k' (K.refl u') :=
  mem_ind (P := fun c => Cd.eq c.code (memCode u' _ μ' m').code u' k' (K.refl u'))
    (fun _ le h₀ m₀ hc => eq_mem cp h₀ m₀ le (hc u (K.refl u)) k' _ μ' m') μ m

/-- The amalgamation of a compatible family of elements of the universe: at every stage, the glued code of the codes
of the members below. -/
def amalg (cp : Compat C g) : USec Bs q := fun _ kt =>
  { L := _
    code := Cd.glue (Cover.res kt (vcover cp)) (fun u h m => (memCode u (K.trans h kt) m.1 m.2).code)
    ok := ⟨fun u h m => (memCode u (K.trans h kt) m.1 m.2).ok,
      fun _ _ m _ kt' m' => mem_coh cp _ m.1 m.2 kt' m'.1 m'.2⟩ }

/-- Every element of the family is related to the restriction of the amalgamation. -/
theorem amalg_spec (cp : Compat C g) (s : K.P) (k : K.le s q) (m : C.C s k) :
    UR s (g s k m) (fun w kw => amalg cp w (K.trans kw k)) :=
  Loc.mono (fun w kw Hw w' kw' =>
    ⟨Cd.eq_glue_right_of (g s k m w kw).code (g s k m w kw).ok _ _ w' kw' (K.refl w') fun _ ku μ =>
        eq_mem cp k m kw (fun z kz => ((Hw w (K.refl w)) z kz).1) (K.trans ku kw') _ μ.1 μ.2,
      Cd.eq_glue_right_of (g s k m w' (K.trans kw' kw)).code (g s k m w' _).ok _ _ w' (K.refl w') kw'
        fun _ ku μ => eq_mem cp k m (K.trans kw' kw) (fun z kz => ((Hw w' kw') z kz).1) ku _ μ.1 μ.2⟩)
    (Loc.her (cp s k m s (K.refl s) m))

/-- The amalgamation is coherent at every stage. -/
theorem amalg_el (cp : Compat C g) (s : K.P) (k : K.le s q) (t : K.P) (kt : K.le t s) :
    Cd.eq (amalg cp s k).code (amalg cp t (K.trans kt k)).code t kt (K.refl t) :=
  Loc.unit fun _ _ _ kw =>
    ⟨fun m m' => mem_coh cp _ m.1 m.2 kw m'.1 m'.2,
      fun m m' => Cd.eq_symm _ _ (mem_coh cp _ m'.1 m'.2 kw m.1 m.2)⟩

end Amalg

/-! ## The amalgamation and the cast of the base codes of the next level -/

/-- The glued code of the empty family, where the empty sieve covers. -/
def botCode {s : K.P} (H : Bot s) : UCode Bs s where
  L := _
  code := Cd.glue (Loc.toCover H) (L := fun u _ m _ _ => (m.2 u (K.refl u)).elim)
    (fun u _ m => (m.2 u (K.refl u)).elim)
  ok := ⟨fun u _ m => (m.2 u (K.refl u)).elim, fun u _ m => (m.2 u (K.refl u)).elim⟩

section Next

variable (S : Base.Amalg Bs)

/-- The amalgamation in a base code of the next level: for the universe the glued code, for the code of a code the
amalgamation of its elements. -/
def NT.gl {p : K.P} : (t : NT Bs p) → (q : K.P) → (h : K.le q p) → (V : Cover K q) →
    (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, max v u + 1} t.L s (K.trans k h)) →
    (∀ s k m, NT.elem t s (K.trans k h) (g s k m)) →
    (∀ s (k : K.le s q) (m : V.C s k) t' (kt : K.le t' s) (m' : V.C t' (K.trans kt k)),
      NT.r t t t' (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h)) (rs (g s k m) kt)
        (g t' (K.trans kt k) m')) →
    {y : Sec.{v, max v u + 1} t.L q h //
      NT.elem t q h y ∧ ∀ s k m, NT.r t t s (K.trans k h) (K.trans k h) (g s k m) (rs y k)}
  | .univ, _, _, V, g, _, hc => ⟨amalg (C := V) (g := g) hc, amalg_el hc, amalg_spec hc⟩
  | .el c, q, h, V, g, he, hc =>
    let y := Cd.elGl S c.ok q h V (fun s k m w kw => (g s k m w kw).down) he hc
    ⟨fun s k => ⟨y.1 s k⟩, y.2.1, y.2.2⟩

/-- The cast between two equal base codes of the next level: the identity on the universe, the cast between two equal
codes; where the empty sieve covers, the amalgamation of the empty family. -/
def NT.cast {p p' : K.P} : (t : NT Bs p) → (t' : NT Bs p') → (q : K.P) → (h : K.le q p) → (h' : K.le q p') →
    NT.e t t' q h h' → (x : Sec.{v, max v u + 1} t.L q h) → NT.elem t q h x →
    {y : Sec.{v, max v u + 1} t'.L q h' // NT.elem t' q h' y ∧ NT.r t t' q h h' x y}
  | .univ, .univ, _, _, _, _, x, hx =>
    ⟨x, hx, Loc.unit fun s k t kt => ⟨hx s k t kt, Cd.eq_symm _ _ (hx s k t kt)⟩⟩
  | .el c, .el c', _, _, _, E, _, hx =>
    ⟨fun s k => ⟨Cd.coe S c.ok c'.ok E _ hx s k⟩, Cd.coe_el S c.ok c'.ok E hx, Cd.coe_rel S c.ok c'.ok E hx⟩
  | .univ, .el c', _, _, h', E, _, _ =>
    let y := Cd.botElem c'.code (Cd.elGl S c'.ok) h' E
    ⟨fun s k => ⟨y.1 s k⟩, y.2, E⟩
  | .el _, .univ, _, _, _, E, _, _ =>
    ⟨fun s k => botCode (Loc.res E s k),
      fun _ _ _ _ => Loc.unit fun u _ w _ =>
        ⟨fun m _ => (m.2 u (K.refl u)).elim, fun m _ => (m.2 w (K.refl w)).elim⟩, E⟩

/-- The base family of the next level has the amalgamation and the cast of its base codes. -/
def Base.Amalg.next : Base.Amalg (Base.next Bs) where
  gl := fun t q h V g he hc => (NT.gl S t q h V g he hc).1
  gl_el := fun t q h V g he hc => (NT.gl S t q h V g he hc).2.1
  gl_spec := fun t q h V g he hc => (NT.gl S t q h V g he hc).2.2
  cast := fun t t' q h h' E x hx => (NT.cast S t t' q h h' E x hx).1
  cast_el := fun t t' q h h' E x hx => (NT.cast S t t' q h h' E x hx).2.1
  cast_spec := fun t t' q h h' E x hx => (NT.cast S t t' q h h' E x hx).2.2

end Next

/-- A base family with its elements, amalgamation and cast. -/
structure Level (K : BasePreorder.{v}) [Topology K] where
  /-- The base family. -/
  Bs : Base.{v, u} K
  [st : Base.Strict Bs]
  /-- The amalgamation and the cast. -/
  am : Base.Amalg Bs

attribute [instance] Level.st

/-- The next level: its base codes are the universe of the level and the codes of that universe. -/
def Level.next (X : Level.{v, u} K) : Level.{v, max v u + 1} K where
  Bs := Base.next X.Bs
  am := X.am.next

/-! ## An instance -/

variable (K)

/-- The base family with one base code, with one element. -/
def Base.unit : Base.{v, u} K where
  T := fun _ => PUnit
  L := fun _ _ _ => PUnit
  r := fun _ _ _ _ _ _ _ => True
  e := fun _ _ _ _ _ => True
  r_mono := fun _ _ _ => trivial
  r_loc := fun _ => trivial
  e_mono := fun _ _ _ => trivial
  e_loc := fun _ => trivial
  r_symm := fun _ => trivial
  e_symm := fun _ => trivial
  eE := fun _ _ => trivial
  eT := fun _ _ => trivial
  rE := fun _ _ _ _ => trivial
  rT := fun _ _ _ _ => trivial

instance Base.unitStrict : Base.Strict (Base.unit.{v, u} K) where
  el := fun _ _ _ _ => True
  el_mono := fun _ _ _ => trivial
  el_rel := fun _ => trivial

/-- The amalgamation and the cast of the instance. -/
def Base.unitAmalg : Base.Amalg (Base.unit.{v, u} K) where
  gl := fun _ _ _ _ _ _ _ _ _ => ⟨⟩
  gl_el := fun _ _ _ _ _ _ _ => trivial
  gl_spec := fun _ _ _ _ _ _ _ _ _ _ => trivial
  cast := fun _ _ _ _ _ _ _ _ _ _ => ⟨⟩
  cast_el := fun _ _ _ _ _ _ _ _ => trivial
  cast_spec := fun _ _ _ _ _ _ _ _ => trivial

variable {K}

section Examples

variable (p : K.P) (C C' : Cover K p)

/-- The base code of the instance. -/
def one : Cd (Base.unit.{v, u} K) p (fun _ _ => PUnit.{max v u + 1}) := Cd.base (Bs := Base.unit K) (p := p) ⟨⟩

/-- The glued code of the constant family over a cover. -/
def gone : Cd (Base.unit.{v, u} K) p
    (fun q h => (_ : C.C q h) → Sec.{v, u} (fun _ _ => PUnit.{max v u + 1}) q (K.refl q)) :=
  Cd.glue C (fun s _ _ => one s)

theorem one_ok : (one.{v, u} p).Ok := fun _ _ => trivial

theorem gone_ok : (gone.{v, u} p C).Ok := ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩

/-- A glued code is equal to the code, in both orders, and to a glued code over another cover. -/
theorem gone_eq_one : Cd.eq (gone.{v, u} p C) (one p) p (K.refl p) (K.refl p) := Loc.unit fun _ _ _ => trivial

example : Cd.eq (one.{v, u} p) (gone p C) p (K.refl p) (K.refl p) := Loc.unit fun _ _ _ => trivial

example : Cd.eq (gone.{v, u} p C) (gone p C') p (K.refl p) (K.refl p) :=
  Loc.unit fun _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩

/-- The product of two glued codes, each over its own cover. -/
def piG := Cd.pi (fun q h x => Cd.el (gone.{v, u} p C) q h x) (gone p C)
  (fun s hs _ _ => gone s (Cover.res hs C'))

/-- The product of the codes. -/
def piO := Cd.pi (fun q h x => Cd.el (one.{v, u} p) q h x) (one p) (fun s _ _ _ => one s)

theorem piG_ok : (piG.{v, u} p C C').Ok :=
  ⟨gone_ok p C, fun _ _ _ => Iff.rfl, fun _ _ _ _ => gone_ok _ _,
    fun _ _ _ _ _ _ _ _ _ => Loc.unit fun _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩⟩

theorem piO_ok : (piO.{v, u} p).Ok :=
  ⟨one_ok p, fun _ _ _ => Iff.rfl, fun _ _ _ _ => one_ok _, fun _ _ _ _ _ _ _ _ _ => trivial⟩

/-- A product of two glued codes over two covers is equal to the product of the codes. -/
theorem piG_eq_piO : Cd.eq (piG.{v, u} p C C') (piO p) p (K.refl p) (K.refl p) :=
  Cd.pi_congr (Base.unitAmalg K) (piG_ok p C C') (piO_ok p) (gone_eq_one p C)
    (fun _ _ _ _ _ _ _ => Loc.unit fun _ _ _ => trivial)

/-- The cast of an element of the product of the glued codes is related to it. -/
example (f) (hf : Cd.el (piG.{v, u} p C C') p (K.refl p) f) :
    Cd.rel (piG p C C') (piO p) p (K.refl p) (K.refl p) f
      (Cd.coe (Base.unitAmalg K) (piG_ok p C C') (piO_ok p) (piG_eq_piO p C C') f hf) :=
  Cd.coe_rel _ _ _ _ _

/-- The codes of the next level of the two products are equal. -/
example :
    Cd.eq (elCode ⟨_, piG.{v, u} p C C', piG_ok p C C'⟩) (elCode ⟨_, piO p, piO_ok p⟩) p (K.refl p) (K.refl p) :=
  (eq_elCode _ _).2 (piG_eq_piO p C C')

/-- The cast in the next level, between the codes of the two products. -/
example (f) (hf : Cd.el (elCode ⟨_, piG.{v, u} p C C', piG_ok p C C'⟩) p (K.refl p) f) :
    Cd.rel (elCode ⟨_, piG p C C', piG_ok p C C'⟩) (elCode ⟨_, piO p, piO_ok p⟩) p (K.refl p) (K.refl p) f
      (Cd.coe (Base.unitAmalg K).next (elCode_ok _) (elCode_ok _) ((eq_elCode _ _).2 (piG_eq_piO p C C')) f hf) :=
  Cd.coe_rel _ _ _ _ _

/-- The section of the glued codes, an element of the universe. -/
def gsec : Sec.{v, max v u + 1} (NT.L (NT.univ : NT (Base.unit.{v, u} K) p)) p (K.refl p) :=
  fun s k => ⟨_, gone s (Cover.res k C), gone_ok _ _⟩

/-- The section of the codes. -/
def osec : Sec.{v, max v u + 1} (NT.L (NT.univ : NT (Base.unit.{v, u} K) p)) p (K.refl p) :=
  fun s _ => ⟨_, one s, one_ok s⟩

/-- The glued code is an element of the code of the universe. -/
example : Cd.el (univCode (Base.unit.{v, u} K) p) p (K.refl p) (gsec p C) :=
  fun _ _ _ _ => Loc.unit fun _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩

/-- It is related there to the code. -/
example :
    Cd.rel (univCode (Base.unit.{v, u} K) p) (univCode (Base.unit K) p) p (K.refl p) (K.refl p) (gsec p C)
      (osec p) :=
  Loc.unit fun _ _ _ _ => ⟨Loc.unit fun _ _ _ => trivial, Loc.unit fun _ _ _ => trivial⟩

/-- Two levels above the instance. -/
example : Level.{v, max v (max v u + 1) + 1} K := (Level.mk (Base.unit.{v, u} K) (Base.unitAmalg K)).next.next

/-- The identity type of two elements of the universe is a code of the universe of the next level. -/
example : (Cd.idc (univCode (Base.unit.{v, u} K) p) (gsec p C) (osec p)).Ok := Cd.idc_ok _ _ _

/-- The glued code and the code are identical elements of the universe. -/
example : Cd.el (Cd.idc (univCode (Base.unit.{v, u} K) p) (gsec p C) (osec p)) p (K.refl p) (fun _ _ => ⟨⟩) :=
  fun _ _ => Loc.unit fun _ _ _ _ => ⟨Loc.unit fun _ _ _ => trivial, Loc.unit fun _ _ _ => trivial⟩

end Examples

end Sheaf.Glue
