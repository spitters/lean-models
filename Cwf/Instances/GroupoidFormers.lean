/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Quot
import Cwf.Bool
import Cwf.Instances.Groupoid

/-!
# Families of types over groupoids: the formers

The natural model `GpdCwF.cwf` (`Cwf/Instances/Groupoid.lean`) has

* `pi`: `Π` at Lean's rule `imax`, computed at each object, the action being conjugation;
* `sig`, `empty`, `boolF`, `quot`: computed at each object;
* `extId`: the identity type of typed terms (`CwF.ExtId`). It has **no** `CwF.ExtIdAll` (`no_extIdAll`): the
  stability of `ExtIdAll.Id` under substitution is asked also for terms that do not have the type
  `A`, and over the groupoid with two isomorphic objects this contradicts reflexivity and
  equality reflection;
* `omega`: `Ω` where the types without computational content are those of level `0`, without
  choice; `omegaTotal`: `Ω` where every subsingleton is classified, with `Classical.choice` for
  the element of an inhabited subsingleton (unique choice).

It has no universe tower (see `Cwf/Instances/Code.lean`).
-/

namespace Cwf

universe u

namespace GpdCwF

open Code

variable {ℓ ℓ' : Nat} {G H : Gpd.{u}}

/-! ## `Π` -/

/-- The dependent functions at an object. -/
abbrev PiEl (A : Fam.{u} ℓ G) (B : Fam.{u} ℓ' (total G A)) (x : G.Obj) : Type u :=
  ∀ a : El (A.obj x), El (B.obj ⟨x, a⟩)

/-- The action on dependent functions: conjugation. -/
def piAct (A : Fam.{u} ℓ G) (B : Fam.{u} ℓ' (total G A)) {x y : G.Obj} (f : G.Hom x y)
    (φ : PiEl A B x) : PiEl A B y :=
  fun a' => B.act (x := ⟨x, A.act (G.inv f) a'⟩) (y := ⟨y, a'⟩) ⟨f, A.act_act_inv f a'⟩
    (φ (A.act (G.inv f) a'))

/-- The action at `a'`, computed from any `a` that goes to `a'`. -/
theorem piAct_eq (A : Fam.{u} ℓ G) (B : Fam.{u} ℓ' (total G A)) {x y : G.Obj} (f : G.Hom x y)
    (φ : PiEl A B x) (a : El (A.obj x)) (a' : El (A.obj y)) (e : A.act f a = a') :
    piAct A B f φ a' = B.act (x := ⟨x, a⟩) (y := ⟨y, a'⟩) ⟨f, e⟩ (φ a) := by
  have key : ∀ (a₀ : El (A.obj x)) (e₀ : A.act f a₀ = a'), a₀ = a →
      B.act (x := ⟨x, a₀⟩) (y := ⟨y, a'⟩) ⟨f, e₀⟩ (φ a₀) =
        B.act (x := ⟨x, a⟩) (y := ⟨y, a'⟩) ⟨f, e⟩ (φ a) := by
    intro a₀ e₀ h
    subst h
    rfl
  exact key _ _ (A.act_injective f ((A.act_act_inv f a').trans e.symm))

/-- The family of dependent functions. -/
@[reducible] def piFam (A : Fam.{u} ℓ G) (B : Fam.{u} ℓ' (total G A)) :
    Fam.{u} (Level.imax ℓ ℓ') G where
  obj x := Code.pi (A.obj x) fun a => B.obj ⟨x, a⟩
  act f φ := (piIso _ _).inv (piAct A B f ((piIso _ _).to φ))
  act_id x φ := by
    refine Eq.trans (congrArg _ (funext fun a' => ?_)) ((piIso _ _).inv_to φ)
    exact (piAct_eq A B (G.id x) _ a' a' (A.act_id x a')).trans (B.act_id ⟨x, a'⟩ _)
  act_comp {x y z} f g φ := by
    refine congrArg _ (funext fun a' => ?_)
    rw [(piIso _ _).to_inv]
    have e₂ : A.act g (A.act (G.inv g) a') = a' := A.act_act_inv g a'
    have e₁ : A.act f (A.act (G.inv f) (A.act (G.inv g) a')) = A.act (G.inv g) a' :=
      A.act_act_inv f _
    rw [piAct_eq A B g _ _ a' e₂, piAct_eq A B f _ _ _ e₁,
      piAct_eq A B (G.comp f g) _ _ a' (by rw [A.act_comp, e₁, e₂])]
    exact B.act_comp (x := ⟨x, _⟩) (y := ⟨y, _⟩) (z := ⟨z, a'⟩) ⟨f, e₁⟩ ⟨g, e₂⟩ _

/-- The function of a section of a `Π`-type at an object. -/
abbrev piAt {A : Fam.{u} ℓ G} {B : Fam.{u} ℓ' (total G A)} (s : Sec (piFam A B)) (x : G.Obj) :
    PiEl A B x := (piIso (A.obj x) fun a => B.obj ⟨x, a⟩).to (s.el x)

theorem piAt_nat {A : Fam.{u} ℓ G} {B : Fam.{u} ℓ' (total G A)} (s : Sec (piFam A B))
    {x y : G.Obj} (f : G.Hom x y) : piAct A B f (piAt s x) = piAt s y :=
  ((piIso _ _).to_inv _).symm.trans (congrArg (piIso _ _).to (s.nat f))

/-- **`Π`-types**, at Lean's rule. -/
def pi : cwf.{u}.PiF Level.imax where
  Pi A B := piFam A B
  subTy_Pi σ A B := by
    refine Fam.mk_congr fun f φ => congrArg _ (funext fun a' => ?_)
    exact piAct_eq A B (σ.map f) ((piIso _ _).to φ) _ a' ((A.sub σ).act_act_inv f a')
  lam A b := ⟨piFam A b.1,
    { el := fun x => (piIso _ _).inv fun a => b.2.el ⟨x, a⟩
      nat := fun {x y} f => by
        refine congrArg _ (funext fun a' => ?_)
        rw [(piIso _ _).to_inv]
        exact b.2.nat (x := ⟨x, _⟩) (y := ⟨y, a'⟩) ⟨f, A.act_act_inv f a'⟩ }⟩
  tp_lam _ _ := rfl
  subTm_lam σ A b := by
    refine Term.ext ?_ fun _ => HEq.rfl
    refine Fam.mk_congr fun f φ => congrArg _ (funext fun a' => ?_)
    exact piAct_eq A b.1 (σ.map f) ((piIso _ _).to φ) _ a' ((A.sub σ).act_act_inv f a')
  unlam A B t h := ⟨B,
    { el := fun X => piAt (t.2.cast h) X.1 X.2
      nat := fun {X Y} F => (piAct_eq A B F.1 (piAt (t.2.cast h) X.1) X.2 Y.2 F.2).symm.trans
        (congrFun (piAt_nat (t.2.cast h) F.1) Y.2) }⟩
  tp_unlam _ _ _ _ := rfl
  unlam_lam _ b _ := Term.ext rfl fun X =>
    heq_of_eq (congrFun ((piIso _ _).to_inv fun a => b.2.el ⟨X.1, a⟩) X.2)
  lam_unlam _ _ t h := Term.ext h.symm fun x =>
    (heq_of_eq ((piIso _ _).inv_to ((t.2.cast h).el x))).trans (t.2.cast_el_heq h x)

/-! ## `Σ` -/

/-- The pairs at an object. -/
abbrev SigEl (A : Fam.{u} ℓ G) (B : Fam.{u} ℓ' (total G A)) (x : G.Obj) : Type u :=
  Σ a : El (A.obj x), El (B.obj ⟨x, a⟩)

/-- The action on pairs. -/
def sigAct (A : Fam.{u} ℓ G) (B : Fam.{u} ℓ' (total G A)) {x y : G.Obj} (f : G.Hom x y)
    (z : SigEl A B x) : SigEl A B y :=
  ⟨A.act f z.1, B.act (x := ⟨x, z.1⟩) (y := ⟨y, A.act f z.1⟩) ⟨f, rfl⟩ z.2⟩

/-- The action on a pair, with the first component known. -/
theorem sigAct_eq (A : Fam.{u} ℓ G) (B : Fam.{u} ℓ' (total G A)) {x y : G.Obj} (f : G.Hom x y)
    (z : SigEl A B x) (a' : El (A.obj y)) (e : A.act f z.1 = a') :
    sigAct A B f z = ⟨a', B.act (x := ⟨x, z.1⟩) (y := ⟨y, a'⟩) ⟨f, e⟩ z.2⟩ := by
  subst e
  rfl

theorem sigAct_snd (A : Fam.{u} ℓ G) (B : Fam.{u} ℓ' (total G A)) {x y : G.Obj} (f : G.Hom x y)
    (z : SigEl A B x) (z' : SigEl A B y) (h : sigAct A B f z = z') (e : A.act f z.1 = z'.1) :
    B.act (x := ⟨x, z.1⟩) (y := ⟨y, z'.1⟩) ⟨f, e⟩ z.2 = z'.2 := by
  subst h
  rfl

/-- The family of pairs. -/
@[reducible] def sigFam (A : Fam.{u} ℓ G) (B : Fam.{u} ℓ' (total G A)) :
    Fam.{u} (max 1 (max ℓ ℓ')) G where
  obj x := Code.sig (A.obj x) fun a => B.obj ⟨x, a⟩
  act f z := (sigIso _ _).inv (sigAct A B f ((sigIso _ _).to z))
  act_id x z := by
    refine Eq.trans (congrArg _ ?_) ((sigIso _ _).inv_to z)
    refine (sigAct_eq A B (G.id x) _ _ (A.act_id x _)).trans ?_
    exact Sigma.ext rfl (heq_of_eq (B.act_id ⟨x, _⟩ _))
  act_comp {x y w} f g z := by
    refine congrArg _ ?_
    rw [(sigIso _ _).to_inv]
    refine (sigAct_eq A B (G.comp f g) _ _ (A.act_comp f g _)).trans ?_
    exact Sigma.ext rfl (heq_of_eq (B.act_comp (x := ⟨x, _⟩) (y := ⟨y, _⟩) (z := ⟨w, _⟩)
      ⟨f, rfl⟩ ⟨g, rfl⟩ _))

/-- The pair of a section of a `Σ`-type at an object. -/
abbrev sigAt {A : Fam.{u} ℓ G} {B : Fam.{u} ℓ' (total G A)} (s : Sec (sigFam A B)) (x : G.Obj) :
    SigEl A B x := (sigIso _ _).to (s.el x)

theorem sigAt_nat {A : Fam.{u} ℓ G} {B : Fam.{u} ℓ' (total G A)} (s : Sec (sigFam A B))
    {x y : G.Obj} (f : G.Hom x y) : sigAct A B f (sigAt s x) = sigAt s y :=
  ((sigIso _ _).to_inv _).symm.trans (congrArg (sigIso _ _).to (s.nat f))

/-- The functor `x ↦ (x, s x)` of a section. -/
@[reducible] def secFun {A : Fam.{u} ℓ G} (s : Sec A) : Gpd.Fun G (total G A) :=
  ⟨fun x => ⟨x, s.el x⟩, fun f => ⟨f, s.nat f⟩, fun _ => rfl, fun _ _ => rfl⟩

/-- The section of pairs. -/
def prSec {A : Fam.{u} ℓ G} {B : Fam.{u} ℓ' (total G A)} (a : Sec A) (b : Sec (B.sub (secFun a))) :
    Sec (sigFam A B) where
  el x := (sigIso (A.obj x) fun a => B.obj ⟨x, a⟩).inv ⟨a.el x, b.el x⟩
  nat {x y} f := by
    refine congrArg (sigIso (A.obj y) fun a => B.obj ⟨y, a⟩).inv ?_
    refine (congrArg (sigAct A B f) ((sigIso _ _).to_inv _)).trans ?_
    refine (sigAct_eq A B f ⟨a.el x, b.el x⟩ _ (a.nat f)).trans ?_
    exact Sigma.ext rfl (heq_of_eq (b.nat f))

theorem sigAt_prSec {A : Fam.{u} ℓ G} {B : Fam.{u} ℓ' (total G A)} (a : Sec A)
    (b : Sec (B.sub (secFun a))) (x : G.Obj) : sigAt (prSec a b) x = ⟨a.el x, b.el x⟩ :=
  (sigIso _ _).to_inv _

/-- The first components. -/
def fstSec {A : Fam.{u} ℓ G} {B : Fam.{u} ℓ' (total G A)} (s : Sec (sigFam A B)) : Sec A where
  el x := (sigAt s x).1
  nat f := congrArg Sigma.fst (sigAt_nat s f)

/-- The second components. -/
def sndSec {A : Fam.{u} ℓ G} {B : Fam.{u} ℓ' (total G A)} (s : Sec (sigFam A B)) :
    Sec (B.sub (secFun (fstSec s))) where
  el x := (sigAt s x).2
  nat f := sigAct_snd A B f _ _ (sigAt_nat s f) _

/-- The second components of a section with known pairs. -/
theorem sndSec_eq {A : Fam.{u} ℓ G} {B : Fam.{u} ℓ' (total G A)} (s : Sec (sigFam A B)) (a : Sec A)
    (b : Sec (B.sub (secFun a))) (h : ∀ x, sigAt s x = ⟨a.el x, b.el x⟩) :
    (⟨B.sub (secFun (fstSec s)), sndSec s⟩ : Term ℓ' G) = ⟨B.sub (secFun a), b⟩ := by
  obtain ⟨e, n⟩ := a
  obtain rfl : e = (fstSec s).el := funext fun x => (congrArg Sigma.fst (h x)).symm
  exact Term.ext rfl fun x => (Sigma.mk.inj (h x)).2

/-- **`Σ`-types.** -/
def sig : cwf.{u}.SigF where
  Sig A B := sigFam A B
  subTy_Sig _ _ _ := rfl
  pr A B a ha b hb := ⟨sigFam A B, prSec (a.2.cast ha) (b.2.cast hb)⟩
  tp_pr _ _ _ _ _ _ := rfl
  fst A _ s hs := ⟨A, fstSec (s.2.cast hs)⟩
  tp_fst _ _ _ _ := rfl
  snd _ B s hs := ⟨B.sub (secFun (fstSec (s.2.cast hs))), sndSec (s.2.cast hs)⟩
  tp_snd _ _ _ _ := rfl
  fst_pr _ _ a ha b hb _ := Term.ext ha.symm fun x =>
    (heq_of_eq (congrArg Sigma.fst (sigAt_prSec (a.2.cast ha) (b.2.cast hb) x))).trans
      (a.2.cast_el_heq ha x)
  snd_pr _ _ a ha b hb _ :=
    (sndSec_eq _ _ _ (sigAt_prSec (a.2.cast ha) (b.2.cast hb))).trans
      (Term.ext hb.symm fun x => b.2.cast_el_heq hb x)
  pr_fst_snd _ _ s hs := Term.ext hs.symm fun x =>
    (heq_of_eq ((sigIso _ _).inv_to _)).trans (s.2.cast_el_heq hs x)
  subTm_fst _ _ _ _ _ _ := rfl
  subTm_snd _ _ _ _ _ _ := rfl

/-! ## `False` -/

/-- The family of a proposition that does not depend on the object. -/
@[reducible] def constProp (P : Prop) (G : Gpd.{u}) : Fam.{u} 0 G :=
  ⟨fun _ => prop P, fun _ a => a, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem absurdAt (e : Term.{u} 0 G) (he : e.1 = constProp False G) (x : G.Obj) : False :=
  holds ((e.2.cast he).el x)

/-- `False`, with its large elimination. -/
def empty : cwf.{u}.EmptyF where
  Empty G := constProp False G
  subTy_Empty _ := rfl
  absurd A e he := ⟨A, ⟨fun x => (absurdAt e he x).elim, fun {x _} _ => (absurdAt e he x).elim⟩⟩
  tp_absurd _ _ _ := rfl
  absurd_unique _ e he _ ht := Term.ext ht fun x => (absurdAt e he x).elim

/-! ## `Bool` -/

/-- The family of the booleans. -/
@[reducible] def boolFam (G : Gpd.{u}) : Fam.{u} 1 G :=
  ⟨fun _ => bool, fun _ b => b, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- The section `b` of the booleans. -/
@[reducible] def boolSec (b : Bool) (G : Gpd.{u}) : Sec (boolFam G) :=
  ⟨fun _ => ULift.up b, fun _ => rfl⟩

/-- The functor `x ↦ (x, b)`. -/
@[reducible] def boolSub (b : Bool) (G : Gpd.{u}) : Gpd.Fun G (total G (boolFam G)) :=
  ⟨fun x => ⟨x, ULift.up b⟩, fun f => ⟨f, rfl⟩, fun _ => rfl, fun _ _ => rfl⟩

/-- The elimination of the booleans by cases. -/
def boolElim {k : Nat} (P : Fam.{u} k (total G (boolFam G))) (t : Sec (P.sub (boolSub true G)))
    (f : Sec (P.sub (boolSub false G))) : Sec P where
  el X :=
    match X with
    | ⟨x, ⟨true⟩⟩ => t.el x
    | ⟨x, ⟨false⟩⟩ => f.el x
  nat {X Y} F :=
    match X, Y, F with
    | ⟨_, ⟨true⟩⟩, ⟨_, ⟨true⟩⟩, ⟨g, _⟩ => t.nat g
    | ⟨_, ⟨false⟩⟩, ⟨_, ⟨false⟩⟩, ⟨g, _⟩ => f.nat g
    | ⟨_, ⟨true⟩⟩, ⟨_, ⟨false⟩⟩, ⟨_, h⟩ => Bool.noConfusion (congrArg ULift.down h)
    | ⟨_, ⟨false⟩⟩, ⟨_, ⟨true⟩⟩, ⟨_, h⟩ => Bool.noConfusion (congrArg ULift.down h)

/-- `Bool`, with its large elimination. -/
def boolF : cwf.{u}.BoolF where
  B G := boolFam G
  subTy_B _ := rfl
  tt G := ⟨boolFam G, boolSec true G⟩
  tp_tt _ := rfl
  subTm_tt _ := rfl
  ff G := ⟨boolFam G, boolSec false G⟩
  tp_ff _ := rfl
  subTm_ff _ := rfl
  elim P t f ht hf := ⟨P, boolElim P (t.2.cast ht) (f.2.cast hf)⟩
  tp_elim _ _ _ _ _ := rfl
  elim_tt _ t _ ht _ := Term.ext ht.symm fun x => t.2.cast_el_heq ht x
  elim_ff _ _ f _ hf := Term.ext hf.symm fun x => f.2.cast_el_heq hf x
  elim_unique _ s hs ht hf := Term.ext hs fun X =>
    match X with
    | ⟨x, ⟨true⟩⟩ => ((s.2.sub (boolSub true _)).cast_el_heq ht x).symm
    | ⟨x, ⟨false⟩⟩ => ((s.2.sub (boolSub false _)).cast_el_heq hf x).symm

/-! ## Identity types -/

/-- The equation of two sections, as a family of propositions. -/
@[reducible] def idFam {A : Fam.{u} ℓ G} (s t : Sec A) : Fam.{u} 0 G where
  obj x := prop (s.el x = t.el x)
  act f e := prove (by rw [← s.nat f, ← t.nat f, holds e])
  act_id _ _ := el_prop _ _
  act_comp _ _ _ := el_prop _ _

/-- **Identity types of typed terms.** -/
def extId : cwf.{u}.ExtId where
  Id _ a b ha hb := idFam (a.2.cast ha) (b.2.cast hb)
  subTy_Id _ _ _ _ _ _ _ _ := rfl
  refl _ a ha := ⟨idFam (a.2.cast ha) (a.2.cast ha), ⟨fun _ => prove rfl, fun _ => el_prop _ _⟩⟩
  tp_refl _ _ _ := rfl
  eq_of_id _ a b e ha hb he := Term.ext (ha.trans hb.symm) fun x =>
    (a.2.cast_el_heq ha x).symm.trans
      ((heq_of_eq (holds ((e.2.cast he).el x))).trans (b.2.cast_el_heq hb x))

/-- The groupoid with two objects and one morphism between any two. -/
@[reducible] def interval : Gpd.{u} where
  Obj := ULift Bool
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  inv _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- The booleans over `interval`, exchanged along the isomorphism of the two objects. -/
def twist : Fam.{u} 1 interval where
  obj _ := bool
  act {x y} _ b := (ULift.up (xor (xor x.down y.down) b.down) : ULift Bool)
  act_id x b := by
    obtain ⟨x⟩ := x
    obtain ⟨b⟩ := b
    cases x <;> cases b <;> rfl
  act_comp {x y z} _ _ b := by
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    obtain ⟨z⟩ := z
    obtain ⟨b⟩ := b
    cases x <;> cases y <;> cases z <;> cases b <;> rfl

/-- The section of `twist` with the value `x` at the object `x`. -/
def twistSec : Sec twist.{u} where
  el x := (ULift.up x.down : ULift Bool)
  nat {x y} _ := by
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    cases x <;> cases y <;> rfl

/-- The functor from the point to an object of `interval`. -/
@[reducible] def pt (b : Bool) : Gpd.Fun point.{u} interval.{u} :=
  ⟨fun _ => ULift.up b, fun _ => PUnit.unit, fun _ => rfl, fun _ _ => rfl⟩

/-- Over the point, a family is its type: actions are identities. -/
theorem fam_point_ext {A B : Fam.{u} ℓ point.{u}} (h : A.obj = B.obj) : A = B := by
  obtain ⟨o, m, i, c⟩ := A
  obtain ⟨o', m', i', c'⟩ := B
  dsimp only at h
  subst h
  exact Fam.mk_congr fun {x _} _ a => (i x a).trans (i' x a).symm

/-- **The model has no `CwF.ExtIdAll`.** Over `interval`, take the constant family of the booleans, its
constant section `false`, and the section of `twist` with values `false`, `true`. An identity
type of these two terms, stable under substitution, is inhabited at the first object (there both
terms are `false`), hence at the second, where they are `false` and `true`. -/
theorem no_extIdAll (I : cwf.{u}.ExtIdAll) : False := by
  let A : Fam.{u} 1 interval := boolFam interval
  let a : Term.{u} 1 interval := ⟨A, boolSec false interval⟩
  let b : Term.{u} 1 interval := ⟨twist, twistSec⟩
  let T : ∀ v : Bool, Term.{u} 1 point := fun v => ⟨boolFam point, boolSec v point⟩
  have hb : ∀ v : Bool, cwf.{u}.subTm (pt v) b = T v := fun v =>
    Term.ext (fam_point_ext rfl) fun _ => HEq.rfl
  have hI : ∀ v : Bool, (I.Id A a b).sub (pt v) = I.Id (boolFam point) (T false) (T v) := by
    intro v
    have h := I.subTy_Id (pt v) A a b
    rw [hb v] at h
    exact h
  -- the proof at the first object
  have r : El ((I.Id (boolFam point) (T false) (T false)).obj PUnit.unit) :=
    ((I.refl (boolFam point) (T false)).2.cast (I.tp_refl (boolFam point) (T false) rfl)).el _
  have r₀ : El ((I.Id A a b).obj (ULift.up false)) :=
    castEl (congrArg (fun F : Fam.{u} 0 point => F.obj PUnit.unit) (hI false)).symm r
  -- moved to the second object
  have r₁ : El ((I.Id A a b).obj (ULift.up true)) :=
    (I.Id A a b).act (x := ULift.up false) (y := ULift.up true) PUnit.unit r₀
  have r₂ : El ((I.Id (boolFam point) (T false) (T true)).obj PUnit.unit) :=
    castEl (congrArg (fun F : Fam.{u} 0 point => F.obj PUnit.unit) (hI true)) r₁
  have e : T false = T true := I.eq_of_id (boolFam point) (T false) (T true)
    ⟨I.Id (boolFam point) (T false) (T true), ⟨fun _ => r₂, fun _ => el_prop _ _⟩⟩ rfl rfl rfl
  have e' := eq_of_heq (Term.el_heq e PUnit.unit)
  exact Bool.noConfusion (congrArg ULift.down e')

/-! ## `Ω` -/

theorem prop_irrel' (s t : Term.{u} 0 G) (h : s.1 = t.1) : s = t :=
  Term.ext h fun x => (s.2.cast_el_heq h x).symm.trans (heq_of_eq (el_prop _ _))

theorem prop_ext' (P Q : Fam.{u} 0 G) (f : Term.{u} 0 (total G P)) (g : Term.{u} 0 (total G Q))
    (hf : f.1 = cwf.subTy (cwf.p P) Q) (hg : g.1 = cwf.subTy (cwf.p Q) P) : P = Q :=
  Fam.ext_prop fun x => prop_ext (fun a => (f.2.cast hf).el ⟨x, a⟩) fun a => (g.2.cast hg).el ⟨x, a⟩

/-- The proposition of a family of level `0`: itself. -/
def toProp : {ℓ : Nat} → Fam.{u} ℓ G → ℓ = 0 → Fam.{u} 0 G
  | 0, A, _ => A
  | n + 1, _, h => absurd h (Nat.succ_ne_zero n)

/-- The proof of `toProp A` in the context `A`. -/
def toPropIn : {ℓ : Nat} → (A : Fam.{u} ℓ G) → (h : ℓ = 0) →
    Sec ((toProp A h).sub (cwf.{u}.p A))
  | 0, A, _ => (cwf.{u}.q A).2
  | n + 1, _, h => absurd h (Nat.succ_ne_zero n)

/-- The element of `A` in the context `toProp A`. -/
def toPropOut : {ℓ : Nat} → (A : Fam.{u} ℓ G) → (h : ℓ = 0) →
    Sec (A.sub (cwf.{u}.p (toProp A h)))
  | 0, A, _ => (cwf.{u}.q A).2
  | n + 1, _, h => absurd h (Nat.succ_ne_zero n)

/-- **`Ω` without choice**: the types without computational content are those of level `0`. -/
def omega : cwf.{u}.OmegaF where
  prop_irrel := prop_irrel'
  NoContent {ℓ _} _ := ℓ = 0
  noContent_subTy _ _ h := h
  noContent_prop _ := rfl
  classify A _ h := toProp A h
  classifyIn A _ h := ⟨_, toPropIn A h⟩
  tp_classifyIn _ _ _ := rfl
  classifyOut A _ h := ⟨_, toPropOut A h⟩
  tp_classifyOut _ _ _ := rfl
  prop_ext := prop_ext'

/-- The functor from the point to an object. -/
@[reducible] def ptAt (x : G.Obj) : Gpd.Fun point.{u} G :=
  ⟨fun _ => x, fun _ => G.id x, fun _ => rfl, fun _ _ => (G.id_comp _).symm⟩

/-- A subsingleton family has at most one element at each object. -/
theorem subsingleton_at {A : Fam.{u} ℓ G} (h : cwf.{u}.IsSubsingleton A) (x : G.Obj)
    (a b : El (A.obj x)) : a = b := by
  have e := h (ptAt x) ⟨A.sub (ptAt x), ⟨fun _ => a, fun _ => A.act_id x a⟩⟩
    ⟨A.sub (ptAt x), ⟨fun _ => b, fun _ => A.act_id x b⟩⟩ rfl rfl
  exact eq_of_heq (Term.el_heq e PUnit.unit)

/-- The proposition that a family is inhabited. -/
@[reducible] def inhFam (A : Fam.{u} ℓ G) : Fam.{u} 0 G where
  obj x := prop (Nonempty (El (A.obj x)))
  act f e := prove ((holds e).elim fun a => ⟨A.act f a⟩)
  act_id _ _ := el_prop _ _
  act_comp _ _ _ := el_prop _ _

/-- **`Ω` with every subsingleton classified**, by the proposition that it is inhabited. -/
noncomputable def omegaTotal : cwf.{u}.OmegaF where
  prop_irrel := prop_irrel'
  NoContent _ := True
  noContent_subTy _ _ _ := trivial
  noContent_prop _ := trivial
  classify A _ _ := inhFam A
  classifyIn A _ _ := ⟨(inhFam A).sub (cwf.{u}.p A),
    ⟨fun X => prove ⟨X.2⟩, fun _ => el_prop _ _⟩⟩
  tp_classifyIn _ _ _ := rfl
  classifyOut A h _ := ⟨A.sub (cwf.{u}.p (inhFam A)),
    ⟨fun X => Classical.choice (holds X.2), fun {_ Y} _ => subsingleton_at h Y.1 _ _⟩⟩
  tp_classifyOut _ _ _ := rfl
  prop_ext := prop_ext'

instance : (omegaTotal.{u}).Total := ⟨fun _ => trivial⟩

/-! ## Quotients -/

/-- The relation at an object. -/
abbrev relAt (A : Fam.{u} ℓ G) (R : cwf.{u}.Ty 0 (cwf.ext2 G A)) (x : G.Obj) :
    El (A.obj x) → El (A.obj x) → Prop :=
  fun a b => Nonempty (El (R.obj ⟨⟨x, a⟩, b⟩))

/-- The action on the quotient. -/
def quotAct (A : Fam.{u} ℓ G) (R : cwf.{u}.Ty 0 (cwf.ext2 G A)) {x y : G.Obj} (f : G.Hom x y) :
    Quot (relAt A R x) → Quot (relAt A R y) :=
  Quot.lift (fun a => Quot.mk _ (A.act f a)) fun a b ⟨e⟩ =>
    Quot.sound ⟨R.act (x := ⟨⟨x, a⟩, b⟩) (y := ⟨⟨y, A.act f a⟩, A.act f b⟩) ⟨⟨f, rfl⟩, rfl⟩ e⟩

/-- The family of quotients. -/
@[reducible] def quotFam (A : Fam.{u} ℓ G) (R : cwf.{u}.Ty 0 (cwf.ext2 G A)) :
    Fam.{u} (max 1 ℓ) G where
  obj x := Code.quot (A.obj x) fun a b => R.obj ⟨⟨x, a⟩, b⟩
  act f z := (quotIso _ _).inv (quotAct A R f ((quotIso _ _).to z))
  act_id x z := by
    refine Eq.trans (congrArg _ ?_) ((quotIso _ _).inv_to z)
    generalize (quotIso _ _).to z = w
    induction w using Quot.ind with
    | mk a => exact congrArg (Quot.mk _) (A.act_id x a)
  act_comp f g z := by
    refine congrArg _ ?_
    rw [(quotIso _ _).to_inv]
    generalize (quotIso _ _).to z = w
    induction w using Quot.ind with
    | mk a => exact congrArg (Quot.mk _) (A.act_comp f g a)

/-- The class of an element. -/
def cls (A : Fam.{u} ℓ G) (R : cwf.{u}.Ty 0 (cwf.ext2 G A)) (x : G.Obj) (a : El (A.obj x)) :
    El ((quotFam A R).obj x) := (quotIso _ _).inv (Quot.mk _ a)

theorem act_cls (A : Fam.{u} ℓ G) (R : cwf.{u}.Ty 0 (cwf.ext2 G A)) {x y : G.Obj} (f : G.Hom x y)
    (a : El (A.obj x)) : (quotFam A R).act f (cls A R x a) = cls A R y (A.act f a) :=
  congrArg _ (congrArg (quotAct A R f) ((quotIso _ _).to_inv _))

/-- Every element of the quotient is a class. -/
theorem cls_ind (A : Fam.{u} ℓ G) (R : cwf.{u}.Ty 0 (cwf.ext2 G A)) (x : G.Obj)
    {P : El ((quotFam A R).obj x) → Prop} (h : ∀ a, P (cls A R x a)) (z) : P z := by
  have key : ∀ w, P ((quotIso _ _).inv w) := fun w =>
    Quot.ind (β := fun w => P ((quotIso _ _).inv w)) h w
  have e := key ((quotIso _ _).to z)
  rw [(quotIso _ _).inv_to] at e
  exact e

/-- The elimination of the quotient at an object. -/
def quotLift (A : Fam.{u} ℓ G) (R : cwf.{u}.Ty 0 (cwf.ext2 G A)) (x : G.Obj) {X : Type u}
    (f : El (A.obj x) → X) (hf : ∀ a b, relAt A R x a b → f a = f b)
    (z : El ((quotFam A R).obj x)) : X :=
  Quot.lift f hf ((quotIso _ _).to z)

theorem quotLift_cls (A : Fam.{u} ℓ G) (R : cwf.{u}.Ty 0 (cwf.ext2 G A)) (x : G.Obj) {X : Type u}
    (f : El (A.obj x) → X) (hf : ∀ a b, relAt A R x a b → f a = f b) (a : El (A.obj x)) :
    quotLift A R x f hf (cls A R x a) = f a :=
  congrArg (Quot.lift f hf) ((quotIso _ _).to_inv _)

/-- A section that respects the relation has equal values at related elements. -/
theorem rel_eq {k : Nat} {A : Fam.{u} ℓ G} {R : cwf.{u}.Ty 0 (cwf.ext2 G A)} {X : Fam.{u} k G}
    {f : Term.{u} k (total G A)} (hf : f.1 = cwf.subTy (cwf.p A) X)
    (hr : cwf.subTm (gpdCat.comp (cwf.p R) (cwf.proj1 A)) f =
      cwf.subTm (gpdCat.comp (cwf.p R) (cwf.proj2 A)) f) (x : G.Obj) (a b : El (A.obj x))
    (h : relAt A R x a b) : (f.2.cast hf).el ⟨x, a⟩ = (f.2.cast hf).el ⟨x, b⟩ := by
  obtain ⟨e⟩ := h
  exact eq_of_heq ((f.2.cast_el_heq hf ⟨x, a⟩).trans
    ((Term.el_heq hr ⟨⟨⟨x, a⟩, b⟩, e⟩).trans (f.2.cast_el_heq hf ⟨x, b⟩).symm))

/-- **Quotients.** -/
def quot : cwf.{u}.QuotF where
  Quot A R := quotFam A R
  subTy_Quot _ _ _ := rfl
  mkHom A R :=
    { obj := fun X => ⟨X.1, cls A R X.1 X.2⟩
      map := fun F => ⟨F.1, (act_cls A R F.1 _).trans (congrArg (cls A R _) F.2)⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  mkHom_p _ _ := rfl
  sound A R := by
    have ho : ∀ z : (total _ R).Obj,
        (⟨z.1.1.1, cls A R z.1.1.1 z.1.1.2⟩ : (total _ (quotFam A R)).Obj) =
          ⟨z.1.1.1, cls A R z.1.1.1 z.1.2⟩ :=
      fun z => congrArg (Sigma.mk _) (congrArg (quotIso _ _).inv (Quot.sound ⟨z.2⟩))
    refine Gpd.Fun.ext ho fun {z z'} f => ?_
    exact total_hom_heq (ho z) (ho z') HEq.rfl
  lift A R X f hf hr := ⟨X.sub (cwf.{u}.p (quotFam A R)),
    { el := fun Y => quotLift A R Y.1 (fun a => (f.2.cast hf).el ⟨Y.1, a⟩)
        (rel_eq hf hr Y.1) Y.2
      nat := fun {Y Z} F => by
        obtain ⟨y, c⟩ := Y
        obtain ⟨z, d⟩ := Z
        obtain ⟨g, hg⟩ := F
        dsimp only at g hg
        subst hg
        refine cls_ind A R y (P := fun c => X.act g (quotLift A R y _ (rel_eq hf hr y) c) =
          quotLift A R z _ (rel_eq hf hr z) ((quotFam A R).act g c)) (fun a => ?_) c
        rw [act_cls, quotLift_cls, quotLift_cls]
        exact (f.2.cast hf).nat (x := ⟨y, a⟩) (y := ⟨z, A.act g a⟩) ⟨g, rfl⟩ }⟩
  tp_lift _ _ _ _ _ _ := rfl
  lift_mk A R _ f hf hr := Term.ext hf.symm fun X =>
    (heq_of_eq (quotLift_cls A R X.1 _ (rel_eq hf hr X.1) X.2)).trans (f.2.cast_el_heq hf X)
  ind A R P h hh := ⟨P,
    { el := fun Y => prove (P := (P.obj Y).down) (cls_ind A R Y.1
        (P := fun z => (P.obj ⟨Y.1, z⟩).down) (fun a => ((h.2.cast hh).el ⟨Y.1, a⟩).down.down) Y.2)
      nat := fun _ => el_prop _ _ }⟩
  tp_ind _ _ _ _ _ := rfl
  mkHom_wk _ _ _ := rfl
  subTm_lift _ _ _ _ _ _ _ _ _ := rfl

end GpdCwF

end Cwf
