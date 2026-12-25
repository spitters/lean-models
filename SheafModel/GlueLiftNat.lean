/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueLift
import SheafModel.GlueNat
import SheafModel.StepIso

/-!
# The natural numbers of two consecutive levels of the sheaf model

The natural numbers of a level of the sheaf model are the constant sheaf of `ULift Nat`: a raw element is a section
of trees (`Sheaf.Glue.LE`) whose leaves are raw elements of the constant family. The natural numbers of the level
above are the same sheaf one universe higher. The code of the level above of the natural numbers of the level
(`liftU`) has as raw elements the `ULift` of the raw elements of the level. This file compares the two.

* `LiftTree.liftTree`: the action on the trees of a map of local values between families of two universes;
  `LiftTree.NR_liftTree`, `LiftTree.elN_liftTree`: it preserves the relation of trees and the elements;
  `LiftTree.NR_liftTree_inv`: a tree is related to its image under two maps whose composite preserves the relation.
* `LiftTree.reS`: the map of the sections of trees of the constant sheaf of `ULift T` on the one-point index, from one
  universe to another, with `reS_el`, `reS_rel`, `reS_reS`.
* `natLift`: the isomorphism in the core of the level above between the code of the level above of the natural
  numbers and the natural numbers of the level above; `natLift_along`, `natLift_num`.
-/

set_option autoImplicit false

universe v u u₁ u₂

namespace SheafModel

open Sheaf Sheaf.Glue

/-! ## Trees over families of two universes -/

namespace LiftTree

open Sheaf.Glue.LE

variable {K : BasePreorder.{v}} [Topology K]

section Tree

variable {p p' : K.P} {L₁ : ∀ q, K.le q p → Type (max v u₁)} {M₁ : ∀ q, K.le q p → Type (max v u₂)}
  {L₂ : ∀ q, K.le q p' → Type (max v u₁)} {M₂ : ∀ q, K.le q p' → Type (max v u₂)}

/-- The map of raw elements given by a map of local values, between families of two universes. -/
@[reducible] def secLift (φ : ∀ s (k : K.le s p), L₁ s k → M₁ s k) {q : K.P} {h : K.le q p}
    (x : Sec.{v, u₁} L₁ q h) : Sec.{v, u₂} M₁ q h :=
  fun s k => φ s (K.trans k h) (x s k)

/-- The action on the trees of a map of local values, between families of two universes. -/
def liftTree (φ : ∀ s (k : K.le s p), L₁ s k → M₁ s k) :
    {s : K.P} → {hs : K.le s p} → Glue.LE.{v, u₁} L₁ s hs → Glue.LE.{v, u₂} M₁ s hs
  | _, _, .ret x => .ret (secLift φ x)
  | _, _, .gn C c => .gn C (fun u k m => liftTree φ (c u k m))

/-- The action on the sections of trees of a map of local values, between families of two universes. -/
def liftS (φ : ∀ s (k : K.le s p), L₁ s k → M₁ s k) {q : K.P} {h : K.le q p}
    (z : Sec.{v, u₁} (Glue.LE.{v, u₁} L₁) q h) : Sec.{v, u₂} (Glue.LE.{v, u₂} M₁) q h :=
  fun s k => liftTree φ (z s k)

variable {φ₁ : ∀ s (k : K.le s p), L₁ s k → M₁ s k} {φ₂ : ∀ s (k : K.le s p'), L₂ s k → M₂ s k}
  {Q : ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u₁} L₁ t k → Sec.{v, u₁} L₂ t k' → Prop}
  {Q' : ∀ t (k : K.le t p) (k' : K.le t p'), Sec.{v, u₂} M₁ t k → Sec.{v, u₂} M₂ t k' → Prop}

/-- Maps of local values that send `Q` to `Q'` send the relation of trees for `Q` to the relation for `Q'`. -/
theorem NR_liftTree (HQ : ∀ t k k' x y, Q t k k' x y → Q' t k k' (secLift φ₁ x) (secLift φ₂ y)) {s : K.P}
    {hs : K.le s p} (τ : Glue.LE.{v, u₁} L₁ s hs) :
    ∀ {s' : K.P} {hs' : K.le s' p'} (τ' : Glue.LE.{v, u₁} L₂ s' hs') (t : K.P) (kt : K.le t s) (kt' : K.le t s'),
      NR Q τ τ' t kt kt' → NR Q' (liftTree φ₁ τ) (liftTree φ₂ τ') t kt kt' := by
  induction τ with
  | ret x =>
    intro s' hs' τ'
    induction τ' with
    | ret x' => exact fun t kt kt' H => Loc.mono (fun u ku G => HQ _ _ _ _ _ G) H
    | gn C' c' ih => exact fun t kt kt' H => Loc.mono (fun u ku G m' => ih u _ m' u _ _ (G m')) H
  | gn C c ih =>
    intro s' hs' τ'
    cases τ' with
    | ret x' => exact fun t kt kt' H => Loc.mono (fun u ku G m => ih u _ m (.ret x') u _ _ (G m)) H
    | gn C' c' =>
      exact fun t kt kt' H => Loc.mono (fun u ku G w kw =>
        ⟨fun m m' => ih _ _ m _ _ _ _ ((G w kw).1 m m'), fun m m' => ih _ _ m _ _ _ _ ((G w kw).2 m m')⟩) H

/-- The action on the sections of trees respects the relation of sections. -/
theorem SR_liftTree (HQ : ∀ t k k' x y, Q t k k' x y → Q' t k k' (secLift φ₁ x) (secLift φ₂ y)) {q : K.P}
    {h : K.le q p} {h' : K.le q p'} {z : Sec.{v, u₁} (Glue.LE.{v, u₁} L₁) q h}
    {z' : Sec.{v, u₁} (Glue.LE.{v, u₁} L₂) q h'} (H : SR Q z z') :
    SR Q' (liftS φ₁ z) (liftS φ₂ z') :=
  Loc.mono (fun _ _ G t kt => ⟨NR_liftTree HQ _ _ t _ _ (G t kt).1, NR_liftTree HQ _ _ t _ _ (G t kt).2⟩) H

/-- A tree that is related to a second tree has its image under two maps, there and back, related to the second
tree, when the composite of the maps preserves the relation of raw elements. -/
theorem NR_liftTree_inv {ψ₁ : ∀ s (k : K.le s p), M₁ s k → L₁ s k}
    (HQ : ∀ t k k' x y, Q t k k' x y → Q t k k' (secLift ψ₁ (secLift φ₁ x)) y) {s : K.P}
    {hs : K.le s p} (τ : Glue.LE.{v, u₁} L₁ s hs) :
    ∀ {s' : K.P} {hs' : K.le s' p'} (τ' : Glue.LE.{v, u₁} L₂ s' hs') (t : K.P) (kt : K.le t s) (kt' : K.le t s'),
      NR Q τ τ' t kt kt' → NR Q (liftTree ψ₁ (liftTree φ₁ τ)) τ' t kt kt' := by
  induction τ with
  | ret x =>
    intro s' hs' τ'
    induction τ' with
    | ret x' => exact fun t kt kt' H => Loc.mono (fun u ku G => HQ _ _ _ _ _ G) H
    | gn C' c' ih => exact fun t kt kt' H => Loc.mono (fun u ku G m' => ih u _ m' u _ _ (G m')) H
  | gn C c ih =>
    intro s' hs' τ'
    cases τ' with
    | ret x' => exact fun t kt kt' H => Loc.mono (fun u ku G m => ih u _ m (.ret x') u _ _ (G m)) H
    | gn C' c' =>
      exact fun t kt kt' H => Loc.mono (fun u ku G w kw =>
        ⟨fun m m' => ih _ _ m _ _ _ _ ((G w kw).1 m m'), fun m m' => ih _ _ m _ _ _ _ ((G w kw).2 m m')⟩) H

end Tree

section El

variable {p : K.P} {L : ∀ q, K.le q p → Type (max v u₁)} {M : ∀ q, K.le q p → Type (max v u₂)}
  {E : ∀ t (k : K.le t p), Sec.{v, u₁} L t k → Prop}
  {Q : ∀ t (k k' : K.le t p), Sec.{v, u₁} L t k → Sec.{v, u₁} L t k' → Prop}
  {E' : ∀ t (k : K.le t p), Sec.{v, u₂} M t k → Prop}
  {Q' : ∀ t (k k' : K.le t p), Sec.{v, u₂} M t k → Sec.{v, u₂} M t k' → Prop}
  {φ : ∀ s (k : K.le s p), L s k → M s k}

/-- A map of local values that sends elements to elements and `Q` to `Q'` sends the trees that are elements to
elements. -/
theorem elN_liftTree (hE : ∀ t k x, E t k x → E' t k (secLift φ x))
    (HQ : ∀ t k k' x y, Q t k k' x y → Q' t k k' (secLift φ x) (secLift φ y)) {s : K.P} {hs : K.le s p}
    (τ : Glue.LE.{v, u₁} L s hs) : elN E Q τ → elN E' Q' (liftTree φ τ) := by
  induction τ with
  | ret x => exact fun e => hE _ _ x e
  | gn C c ih =>
    exact fun e => ⟨fun u k m => ih u k m (e.1 u k m),
      fun u k m w kw m' => NR_liftTree HQ _ _ w _ _ (e.2 u k m w kw m')⟩

/-- A map of local values that sends elements to elements and `Q` to `Q'` sends the sections that are elements to
elements. -/
theorem elS_liftTree (hE : ∀ t k x, E t k x → E' t k (secLift φ x))
    (HQ : ∀ t k k' x y, Q t k k' x y → Q' t k k' (secLift φ x) (secLift φ y)) {q : K.P} {h : K.le q p}
    {z : Sec.{v, u₁} (Glue.LE.{v, u₁} L) q h} (H : elS E Q z) :
    elS E' Q' (liftS φ z) :=
  fun s k => ⟨elN_liftTree hE HQ _ (H s k).1, fun t kt => NR_liftTree HQ _ _ t _ _ ((H s k).2 t kt)⟩

end El

/-! ## The constant sheaf of a type in two universes -/

section Const

/-- The family of types of the constant sheaf of a type, on the index with one point. -/
abbrev XC.{w} (T : Type) : PUnit.{w + 1} → Type w :=
  fun _ => ULift.{w} T

variable {T : Type}

/-- The local values of the constant sheaf of a type, from one universe to another. -/
@[reducible] def reT (p : K.P) : ∀ s (k : K.le s p), ConstL.{v, u₁} (XC.{max v u₁} T) PUnit.unit p s k →
    ConstL.{v, u₂} (XC.{max v u₂} T) PUnit.unit p s k :=
  fun _ _ a => ⟨a.down⟩

omit [Topology K] in
theorem constQ_re {p p' : K.P} (t : K.P) (k : K.le t p) (k' : K.le t p')
    (x : Sec.{v, u₁} (ConstL.{v, u₁} (XC.{max v u₁} T) PUnit.unit p) t k)
    (y : Sec.{v, u₁} (ConstL.{v, u₁} (XC.{max v u₁} T) PUnit.unit p') t k')
    (H : ConstQ.{v, u₁} (XC.{max v u₁} T) PUnit.unit PUnit.unit t k k' x y) :
    ConstQ.{v, u₂} (XC.{max v u₂} T) PUnit.unit PUnit.unit t k k' (secLift (reT.{v, u₁, u₂} p) x)
      (secLift (reT.{v, u₁, u₂} p') y) :=
  H.elim fun e A => ⟨rfl, congrArg (fun a : ULift.{max v u₁} T => (⟨a.down⟩ : ULift.{max v u₂} T))
    ((constTp_self e).1 A)⟩

omit [Topology K] in
theorem constE_re {p : K.P} (t : K.P) (k : K.le t p)
    (x : Sec.{v, u₁} (ConstL.{v, u₁} (XC.{max v u₁} T) PUnit.unit p) t k)
    (H : ConstE.{v, u₁} (XC.{max v u₁} T) PUnit.unit t k x) :
    ConstE.{v, u₂} (XC.{max v u₂} T) PUnit.unit t k (secLift (reT.{v, u₁, u₂} p) x) :=
  fun u ku => congrArg (fun a : ULift.{max v u₁} T => (⟨a.down⟩ : ULift.{max v u₂} T)) (H u ku)

/-- **The sections of trees of the constant sheaf of a type, from one universe to another.** -/
def reS {p q : K.P} {h : K.le q p}
    (z : Sec.{v, u₁} (Glue.LE.{v, u₁} (ConstL.{v, u₁} (XC.{max v u₁} T) PUnit.unit p)) q h) :
    Sec.{v, u₂} (Glue.LE.{v, u₂} (ConstL.{v, u₂} (XC.{max v u₂} T) PUnit.unit p)) q h :=
  liftS (reT.{v, u₁, u₂} p) z

/-- The map sends elements to elements. -/
theorem reS_el {p q : K.P} {h : K.le q p}
    {z : Sec.{v, u₁} (Glue.LE.{v, u₁} (ConstL.{v, u₁} (XC.{max v u₁} T) PUnit.unit p)) q h}
    (H : elS (ConstE.{v, u₁} (XC.{max v u₁} T) PUnit.unit) (ConstQ.{v, u₁} (XC.{max v u₁} T) PUnit.unit PUnit.unit) z) :
    elS (ConstE.{v, u₂} (XC.{max v u₂} T) PUnit.unit) (ConstQ.{v, u₂} (XC.{max v u₂} T) PUnit.unit PUnit.unit)
      (reS.{v, u₁, u₂} z) :=
  elS_liftTree (constE_re.{v, u₁, u₂}) (constQ_re.{v, u₁, u₂}) H

/-- The map sends related sections, of the codes at two stages, to related sections. -/
theorem reS_rel {p p' q : K.P} {h : K.le q p} {h' : K.le q p'}
    {z : Sec.{v, u₁} (Glue.LE.{v, u₁} (ConstL.{v, u₁} (XC.{max v u₁} T) PUnit.unit p)) q h}
    {z' : Sec.{v, u₁} (Glue.LE.{v, u₁} (ConstL.{v, u₁} (XC.{max v u₁} T) PUnit.unit p')) q h'}
    (H : SR (ConstQ.{v, u₁} (XC.{max v u₁} T) PUnit.unit PUnit.unit) z z') :
    SR (ConstQ.{v, u₂} (XC.{max v u₂} T) PUnit.unit PUnit.unit) (reS.{v, u₁, u₂} z) (reS.{v, u₁, u₂} z') :=
  SR_liftTree (constQ_re.{v, u₁, u₂}) H

/-- The image of a section in the other universe and back is related to every section the section is related to. -/
theorem reS_reS {p p' q : K.P} {h : K.le q p} {h' : K.le q p'}
    {z : Sec.{v, u₁} (Glue.LE.{v, u₁} (ConstL.{v, u₁} (XC.{max v u₁} T) PUnit.unit p)) q h}
    {z' : Sec.{v, u₁} (Glue.LE.{v, u₁} (ConstL.{v, u₁} (XC.{max v u₁} T) PUnit.unit p')) q h'}
    (H : SR (ConstQ.{v, u₁} (XC.{max v u₁} T) PUnit.unit PUnit.unit) z z') :
    SR (ConstQ.{v, u₁} (XC.{max v u₁} T) PUnit.unit PUnit.unit) (reS.{v, u₂, u₁} (reS.{v, u₁, u₂} z)) z' :=
  Loc.mono (fun _ _ G t kt =>
    ⟨NR_liftTree_inv (φ₁ := reT.{v, u₁, u₂} p) (ψ₁ := reT.{v, u₂, u₁} p) (fun _ _ _ _ _ A => A) _ _ t _ _ (G t kt).1,
      NR_liftTree_inv (φ₁ := reT.{v, u₁, u₂} p) (ψ₁ := reT.{v, u₂, u₁} p) (fun _ _ _ _ _ A => A) _ _ t _ _
        (G t kt).2⟩) H

end Const

end LiftTree

/-! ## The natural numbers -/

namespace NatLift

open NatModel LiftTree

variable {K : BasePreorder.{v}} [Topology K] [XE : ExtraBase.{v, u} K]

section Raw

variable {p p' q : K.P} {h : K.le q p} {h' : K.le q p'}

/-- A raw element of the code of the level above of the natural numbers, as a raw element of the natural numbers of
the level above. -/
def upRaw (x : Sec.{v, max v u + 1} (liftUCode (natU.{v, u} K p)).L q h) : NSec.{v, max v u + 1} K p q h :=
  reS.{v, u, max v u + 1} (fun s k => (x s k).down)

/-- A raw element of the natural numbers of the level above, as a raw element of the code of the level above of the
natural numbers. -/
def downRaw (y : NSec.{v, max v u + 1} K p q h) : Sec.{v, max v u + 1} (liftUCode (natU.{v, u} K p)).L q h :=
  fun s k => ⟨reS.{v, max v u + 1, u} y s k⟩

theorem upRaw_el {x : Sec.{v, max v u + 1} (liftUCode (natU.{v, u} K p)).L q h}
    (hx : Cd.el (liftUCode (natU.{v, u} K p)).code q h x) : NElem.{v, max v u + 1} q h (upRaw x) :=
  reS_el.{v, u, max v u + 1} hx

theorem downRaw_el {y : NSec.{v, max v u + 1} K p q h} (hy : NElem.{v, max v u + 1} q h y) :
    Cd.el (liftUCode (natU.{v, u} K p)).code q h (downRaw y) :=
  reS_el.{v, max v u + 1, u} hy

theorem upRaw_hrel {x : Sec.{v, max v u + 1} (liftUCode (natU.{v, u} K p)).L q h}
    {y : Sec.{v, max v u + 1} (liftUCode (natU.{v, u} K p')).L q h'}
    (r : HRel (liftUCode (natU.{v, u} K p)) (liftUCode (natU.{v, u} K p')) q h h' x y) :
    HRel (natU.{v, max v u + 1} (XE := nextExtra.{v, u} K) K p) (natU.{v, max v u + 1} (XE := nextExtra.{v, u} K) K p')
      q h h' (upRaw x) (upRaw y) :=
  natHRel.{v, max v u + 1} (XE := nextExtra.{v, u} K) (reS_rel.{v, u, max v u + 1} (T := Nat)
    (z := fun s k => (x s k).down) (z' := fun s k => (y s k).down) r.2)

theorem downRaw_hrel {x : NSec.{v, max v u + 1} K p q h} {y : NSec.{v, max v u + 1} K p' q h'}
    (r : HRel (natU.{v, max v u + 1} (XE := nextExtra.{v, u} K) K p)
      (natU.{v, max v u + 1} (XE := nextExtra.{v, u} K) K p') q h h' x y) :
    HRel (liftUCode (natU.{v, u} K p)) (liftUCode (natU.{v, u} K p')) q h h' (downRaw x) (downRaw y) :=
  ⟨natE.{v, u} q h h', reS_rel.{v, max v u + 1, u} r.2⟩

theorem down_up_hrel {x : Sec.{v, max v u + 1} (liftUCode (natU.{v, u} K p)).L q h}
    {y : Sec.{v, max v u + 1} (liftUCode (natU.{v, u} K p')).L q h'}
    (r : HRel (liftUCode (natU.{v, u} K p)) (liftUCode (natU.{v, u} K p')) q h h' x y) :
    HRel (liftUCode (natU.{v, u} K p)) (liftUCode (natU.{v, u} K p')) q h h' (downRaw (upRaw x)) y :=
  ⟨r.1, reS_reS.{v, u, max v u + 1} (T := Nat) (h := h) (h' := h') (z := fun s k => (x s k).down)
    (z' := fun s k => (y s k).down) r.2⟩

theorem up_down_hrel {x : NSec.{v, max v u + 1} K p q h} {y : NSec.{v, max v u + 1} K p' q h'}
    (r : HRel (natU.{v, max v u + 1} (XE := nextExtra.{v, u} K) K p)
      (natU.{v, max v u + 1} (XE := nextExtra.{v, u} K) K p') q h h' x y) :
    HRel (natU.{v, max v u + 1} (XE := nextExtra.{v, u} K) K p)
      (natU.{v, max v u + 1} (XE := nextExtra.{v, u} K) K p') q h h' (upRaw (downRaw x)) y :=
  natHRel.{v, max v u + 1} (XE := nextExtra.{v, u} K) (reS_reS.{v, max v u + 1, u} (T := Nat) (z := x) (z' := y) r.2)

end Raw

variable (K)

/-- The code of the level above of the natural numbers of the level. -/
abbrev NL (p : K.P) : GU (nextLevel.{v, u} K) p 1 :=
  liftU (gNat.{v, u} K p)

/-- The natural numbers of the level above. -/
abbrev NU (p : K.P) : GU (nextLevel.{v, u} K) p 1 :=
  gNat.{v, max v u + 1} (XE := nextExtra.{v, u} K) K p

variable {K}

/-- An element of the code of the level above of the natural numbers, as a natural number of the level above. -/
def toEl {q : K.P} (y : GEl (NL.{v, u} K q).code) : GEl (NU.{v, u} K q).code :=
  ⟨upRaw y.val, upRaw_el y.el⟩

/-- A natural number of the level above, as an element of the code of the level above of the natural numbers. -/
def fromEl {q : K.P} (y : GEl (NU.{v, u} K q).code) : GEl (NL.{v, u} K q).code :=
  ⟨downRaw y.val, downRaw_el y.el⟩

variable (K)

/-- The function from the code of the level above of the natural numbers to the natural numbers of the level
above. -/
def natTo (p : K.P) : KripkeFunction (nextCore.{v, u} K) (NL.{v, u} K p)
    (constFamily (nextCore.{v, u} K) (NL.{v, u} K p) (NU.{v, u} K p)) :=
  KripkeFunction.mkConst (fun {_} _ y => toEl y)
    (fun {_} h {y y'} r => (related_iff (A := (NU.{v, u} K p).res h) (B := (NU.{v, u} K p).res h) _ _).2
      (upRaw_hrel ((related_iff (A := (NL.{v, u} K p).res h) (B := (NL.{v, u} K p).res h) y y').1 r)))
    (fun {_ _} h h' y =>
      (related_iff (A := ((NU.{v, u} K p).res h).res h') (B := (NU.{v, u} K p).res (K.trans h' h)) _ _).2
        ((gResEl_hrel (A := (NU.{v, u} K p).code.res h) h' (toEl y)).symm.trans
          (upRaw_hrel ((gResEl_hrel (A := (NL.{v, u} K p).code.res h) h' y).trans
            ((related_iff (A := ((NL.{v, u} K p).res h).res h') (B := (NL.{v, u} K p).res (K.trans h' h)) _ _).1
              (resR_related h h' y))))))

/-- The function from the natural numbers of the level above to the code of the level above of the natural
numbers. -/
def natFrom (p : K.P) : KripkeFunction (nextCore.{v, u} K) (NU.{v, u} K p)
    (constFamily (nextCore.{v, u} K) (NU.{v, u} K p) (NL.{v, u} K p)) :=
  KripkeFunction.mkConst (fun {_} _ y => fromEl y)
    (fun {_} h {y y'} r => (related_iff (A := (NL.{v, u} K p).res h) (B := (NL.{v, u} K p).res h) _ _).2
      (downRaw_hrel ((related_iff (A := (NU.{v, u} K p).res h) (B := (NU.{v, u} K p).res h) y y').1 r)))
    (fun {_ _} h h' y =>
      (related_iff (A := ((NL.{v, u} K p).res h).res h') (B := (NL.{v, u} K p).res (K.trans h' h)) _ _).2
        ((gResEl_hrel (A := (NL.{v, u} K p).code.res h) h' (fromEl y)).symm.trans
          (downRaw_hrel ((gResEl_hrel (A := (NU.{v, u} K p).code.res h) h' y).trans
            ((related_iff (A := ((NU.{v, u} K p).res h).res h') (B := (NU.{v, u} K p).res (K.trans h' h)) _ _).1
              (resR_related h h' y))))))

end NatLift

open NatModel NatLift

variable {K : BasePreorder.{v}} [Topology K] [XE : ExtraBase.{v, u} K]

/-- **The code of the level above of the natural numbers of a level is isomorphic to the natural numbers of the
level above.** -/
def natLift (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) (p : K.P) :
    KIso (nextCore.{v, u} K) (liftU ((glueFullNatE.{v, u} K Goal hG).natC p))
      ((glueFullNatE.{v, max v u + 1} (XE := nextExtra.{v, u} K) K Goal hG).natC p) where
  to := natTo.{v, u} K p
  inv := natFrom.{v, u} K p
  inv_to := fun {_} h x => (related_iff (A := (NL.{v, u} K p).res h) (B := (NL.{v, u} K p).res h) _ _).2
    (down_up_hrel (GEl.hrel x))
  to_inv := fun {_} h y => (related_iff (A := (NU.{v, u} K p).res h) (B := (NU.{v, u} K p).res h) _ _).2
    (up_down_hrel (GEl.hrel y))

/-- The isomorphism at a later stage is the restriction of the isomorphism. -/
theorem natLift_along (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) {p q : K.P} (h : K.le q p) :
    KIso.Along h (natLift.{v, u} Goal hG p) (natLift.{v, u} Goal hG q) :=
  ⟨fun {_} h' y y₁ r =>
      (related_iff (A := (NU.{v, u} K p).res (K.trans h' h)) (B := (NU.{v, u} K q).res h') _ _).2
        (upRaw_hrel ((related_iff (A := (NL.{v, u} K p).res (K.trans h' h)) (B := (NL.{v, u} K q).res h') y y₁).1 r)),
    fun {_} h' y y₁ r =>
      (related_iff (A := (NL.{v, u} K p).res (K.trans h' h)) (B := (NL.{v, u} K q).res h') _ _).2
        (downRaw_hrel
          ((related_iff (A := (NU.{v, u} K p).res (K.trans h' h)) (B := (NU.{v, u} K q).res h') y y₁).1 r))⟩

/-- **The isomorphism sends numerals to numerals.** -/
theorem natLift_num (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) (p : K.P) (k : Nat) :
    Related ((nextCore.{v, u} K).S p)
      ((natLift.{v, u} Goal hG p).to.f (K.refl p) (atR _ (liftUpEl ((glueFullNatE.{v, u} K Goal hG).num p k))))
      ((glueFullNatE.{v, max v u + 1} (XE := nextExtra.{v, u} K) K Goal hG).num p k) :=
  Related.symm ((related_iff (A := NU.{v, u} K p) (B := (NU.{v, u} K p).res (K.refl p))
      (gNum.{v, max v u + 1} (XE := nextExtra.{v, u} K) K p k) _).2
    (upRaw_hrel ((related_iff (A := NL.{v, u} K p) (B := (NL.{v, u} K p).res (K.refl p))
      (liftUpEl (A := gNat.{v, u} K p) (gNum.{v, u} K p k)) _).1
        (atR_related (C := nextCore.{v, u} K) (A := NL.{v, u} K p)
          (liftUpEl (A := gNat.{v, u} K p) (gNum.{v, u} K p k))))))

end SheafModel
