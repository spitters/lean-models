/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueAccProp
import Sheaf.Glue.UniverseLaws
import Sheaf.Glue.Checks

/-!
# The closure of stagewise accessibility under covers, with its recursor into every level

In the sheaf model over a preorder with an arbitrary topology, the stagewise inductive predicate `KAcc` is not closed
under covers. Its closure under covers, `LocAcc R h x` ("the restrictions of `x` to a cover are accessible"), is a
closed sieve. This file shows that this family

* has the inversion of accessibility (`glueAccFamily X : AccFamily (glueCore X)`), and
* has the recursor into every level (`glueAccRec X : AccRec (glueCore X) (glueAccFamily X)`), for every topology:
  on the cover where the element is stagewise accessible the recursor is the stagewise recursor `recVal` (large
  elimination of `KAcc`); the local values are compatible (`RecGraph.nat`) and are glued by the amalgamation of the
  universe of sheaves (`Cd.elGl`). The glued element is characterised by `glueRec_spec`: its restriction to a stage
  where the element is stagewise accessible is the stagewise recursor.

The introduction rule of the family is a condition on the topology and the level, the *shift* (`Shift X`):
if all predecessors of `x` are accessible on covers, then `x` is accessible on a cover. It is equivalent to the
introduction rule (`shift_iff_intro`). Under the shift the family is an `AccFormer` (`glueAccFormer`) and a `FullAcc`
(`glueFullAcc`), and it coincides with the least admissible family `AccCl` of `GlueAccProp.lean`
(`locAcc_iff_accCl`). The shift holds when stagewise accessibility is local (`shift_of_kacc_local`), in particular
for the trivial topology (`shift_triv`).
-/

set_option autoImplicit false

universe u v w

namespace SheafModel

open Sheaf Sheaf.Glue

/-! ## A lemma on the graph of the recursor, over a Kripke core -/

section Generic

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K} {F : AccFamily C} {p : K.P} {ℓ ℓ' : Nat}
  {A : (C.S p).U ℓ} {R : KripkeRelation C A} {M : KripkeMotive C (F.acc A R) ℓ'} {g : AccStep C F R M}

/-- The restriction of the step at induction hypotheses that are related to the values of the recursor is related
to a value of the recursor at an element related to the restriction. -/
theorem RecGraph.of_step {q s : K.P} {h : K.le q p} {h' : K.le s q} {x : (C.S q).El (C.resU h A)}
    {ax : (C.S q).El ((F.acc A R).fam h x)} (ih : AccHyps C F R M h x) {k : K.le s p}
    {x' : (C.S s).El (C.resU k A)} {ax' : (C.S s).El ((F.acc A R).fam k x')} {v' : (C.S s).El (M.M k x' ax')}
    (H' : RecGraph F g k x' ax' v') (rx : Related (C.S s) (C.resEl h' x) x')
    (hih : ∀ {t : K.P} (h'' : K.le t s) (y : (C.S t).El (C.resU (K.trans (K.trans h'' h') h) A))
      (r : (C.S t).El (R.rel (K.trans (K.trans h'' h') h) y (resR C h (K.trans h'' h') x)))
      (ay : (C.S t).El ((F.acc A R).fam (K.trans (K.trans h'' h') h) y))
      (_ : (C.S t).El (R.rel (K.trans h'' k) y (resR C k h'' x')))
      (w : (C.S t).El (M.M (K.trans (K.trans h'' h') h) y ay)),
      RecGraph F g (K.trans (K.trans h'' h') h) y ay w → Related (C.S t) (ih.f (K.trans h'' h') y r ay) w) :
    Related (C.S s) (C.resEl h' (g.f h x ax ih)) v' := by
  cases H' with
  | intro _ _ _ ih' hih' =>
    exact g.coh h h' x ax ih x' ax' ih' rx (fun {t} h'' y r ay r' ay' =>
      Related.trans (hih h'' y r ay r' _ (hih' h'' y r' ay))
        (RecGraph.unique (hih' h'' y r' ay) (hih' h'' y r' ay')))

end Generic

section Glue

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u} K}

/-! ## The family -/

section Fam

variable {p : K.P} {ℓ : Nat} {A : GU X p ℓ} (R : KripkeRelation (glueCore X) A)

/-- **Accessibility on a cover**: the restrictions of the element to the stages of a cover are stagewise
accessible. -/
abbrev LocAcc {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A)) : Prop :=
  Loc q (fun _ kt => KAcc (glueCore X) R (K.trans kt h) (resR (glueCore X) h kt x))

/-- **The proposition of accessibility on a cover**: the closed sieve of the stages on a cover of which the
restrictions of the element are stagewise accessible. -/
def locAccProp {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A)) : GProp.{v, u} q where
  P := fun s k => Loc s (fun _ kt =>
    KAcc (glueCore X) R (K.trans (K.trans kt k) h) (resR (glueCore X) h (K.trans kt k) x))
  mono := fun _ _ H t kt => Loc.res H t kt
  closed := fun _ _ H => Loc.join H

/-- The code of level `0` of the proposition of accessibility on a cover. -/
def locAccU {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A)) : GU X q 0 :=
  ⟨(locAccProp R h x).toCode X, fun _ => ⟨locAccProp R h x, rfl⟩⟩

theorem locAccU_holds {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A)) (s : K.P)
    (k : K.le s q) :
    (locAccU R h x).Holds s k ↔
      Loc s (fun _ kt => KAcc (glueCore X) R (K.trans (K.trans kt k) h) (resR (glueCore X) h (K.trans kt k) x)) :=
  Iff.rfl

/-- **The family of the propositions of accessibility on a cover.** -/
def locAccFam : KripkeFamily (glueCore X) A 0 where
  fam := fun {_} h x => locAccU R h x
  resp := fun {_} h {x y} r => GU.codeEq_of_iff (X := X) (locAccU R h x) (locAccU R h y) fun s k =>
    ⟨fun H => (locAccU_holds R h y s k).2 (Loc.mono (fun _ kt a =>
        a.of_related (resR_congr (glueCore X) (K.trans kt k) (Related.of_eqv r))) ((locAccU_holds R h x s k).1 H)),
      fun H => (locAccU_holds R h x s k).2 (Loc.mono (fun _ kt a =>
        a.of_related (resR_congr (glueCore X) (K.trans kt k) (Related.symm (Related.of_eqv r))))
        ((locAccU_holds R h y s k).1 H))⟩
  nat := fun {_ _} h h' x => GU.codeEq_of_iff (X := X) (GU.res (locAccU R h x) h')
    (locAccU R (K.trans h' h) (resR (glueCore X) h h' x)) fun s k =>
    ⟨fun H => (locAccU_holds R (K.trans h' h) (resR (glueCore X) h h' x) s k).2 (Loc.mono (fun _ kt a =>
        a.of_related (Related.symm (resR_resR (glueCore X) h h' (K.trans kt k) x)))
        ((locAccU_holds R h x s (K.trans k h')).1 H)),
      fun H => (locAccU_holds R h x s (K.trans k h')).2 (Loc.mono (fun _ kt a =>
        a.of_related (resR_resR (glueCore X) h h' (K.trans kt k) x))
        ((locAccU_holds R (K.trans h' h) (resR (glueCore X) h h' x) s k).1 H))⟩

/-- An element of the proposition of accessibility on a cover gives accessibility on a cover. -/
theorem locAccOfEl {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A))
    (e : ((glueCore X).S q).El ((locAccFam R).fam h x)) : LocAcc R h x :=
  (locAccProp R h x).holds_of_el (X := X) e

/-- Accessibility on a cover gives an element of the proposition of accessibility on a cover. -/
def elOfLocAcc {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A)) (a : LocAcc R h x) :
    ((glueCore X).S q).El ((locAccFam R).fam h x) :=
  (locAccProp R h x).elem (X := X) a

variable {R}

/-- Stagewise accessibility gives accessibility on a cover. -/
theorem locAcc_of_kacc {q : K.P} {h : K.le q p} {x : ((glueCore X).S q).El ((glueCore X).resU h A)}
    (a : KAcc (glueCore X) R h x) :
    LocAcc R h x :=
  Loc.unit fun _ kt => a.mono kt _ (Related.cast _ _)

/-- **Inversion**: the predecessors of an element that is accessible on a cover are accessible on a cover. -/
theorem locAcc_inv {q : K.P} {h : K.le q p} {x : ((glueCore X).S q).El ((glueCore X).resU h A)}
    (H : LocAcc R h x) {s : K.P} (h' : K.le s q) (y : ((glueCore X).S s).El ((glueCore X).resU (K.trans h' h) A))
    (r : ((glueCore X).S s).El (R.rel (K.trans h' h) y (resR (glueCore X) h h' x))) : LocAcc R (K.trans h' h) y :=
  Loc.mono (fun t kt a => KAcc.inv a (K.refl t) (resR (glueCore X) (K.trans h' h) kt y)
    (((glueCore X).S t).cast (R.coh (K.trans h' h) kt y (resR (glueCore X) h h' x) _ _ (Related.cast _ _)
      (Related.trans (resEl_resR (glueCore X) h h' kt x) (Related.symm (resR_refl (glueCore X) _ _))))
      ((glueCore X).resEl kt r)))
    (Loc.res H s h')

/-- Accessibility on a cover is monotone along restriction, up to the relation of the elements. -/
theorem locAcc_mono {q : K.P} {h : K.le q p} {x : ((glueCore X).S q).El ((glueCore X).resU h A)}
    (H : LocAcc R h x) {s : K.P} (h' : K.le s q) (x' : ((glueCore X).S s).El ((glueCore X).resU (K.trans h' h) A))
    (r : Related ((glueCore X).S s) ((glueCore X).resEl h' x) x') : LocAcc R (K.trans h' h) x' :=
  Loc.mono (fun _ kt a => KAcc.of_related a (Related.trans (Related.symm (Related.cast _ _))
    (Related.trans (Related.symm ((glueCore X).resEl_trans_related h' kt x))
      (Related.trans ((glueCore X).resEl_related kt r) (Related.cast _ _))))) (Loc.res H s h')

/-- Accessibility on a cover has local character. -/
theorem locAcc_loc {q : K.P} {h : K.le q p} {x : ((glueCore X).S q).El ((glueCore X).resU h A)}
    (H : Loc q (fun _ k => LocAcc R (K.trans k h) (resR (glueCore X) h k x))) : LocAcc R h x :=
  Loc.join (Loc.mono (fun _ k Hs => Loc.mono (fun _ kt a => KAcc.of_related a (resR_resR (glueCore X) h k kt x)) Hs) H)

end Fam

/-- The families of the propositions of accessibility on a cover of two relations related along an arrow of stages
are related. -/
theorem locAccFam_along {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : GU X p ℓ} {A₁ : GU X q ℓ}
    {R : KripkeRelation (glueCore X) A} {R₁ : KripkeRelation (glueCore X) A₁} (hA : CodeAlong (glueCore X) h A A₁)
    (hR : RelationAlong (glueCore X) h R R₁) : FamilyAlong (glueCore X) h (locAccFam R) (locAccFam R₁) :=
  fun {_} h' y y₁ ry => GU.codeEq_of_iff (X := X) (locAccU R (K.trans h' h) y) (locAccU R₁ h' y₁) fun s k =>
    ⟨fun H => (locAccU_holds R₁ h' y₁ s k).2 (Loc.mono (fun _ kt a =>
        KAcc.along_mp hA hR a (K.trans (K.trans kt k) h') _ (resR_congr (glueCore X) (K.trans kt k) ry))
        ((locAccU_holds R (K.trans h' h) y s k).1 H)),
      fun H => (locAccU_holds R (K.trans h' h) y s k).2 (Loc.mono (fun _ kt a =>
        KAcc.along_mpr hA hR a _ (resR_congr (glueCore X) (K.trans kt k) ry))
        ((locAccU_holds R₁ h' y₁ s k).1 H))⟩

variable (X)

/-- **The closure of stagewise accessibility under covers is a family with the inversion of accessibility**, for
an arbitrary topology. -/
def glueAccFamily : AccFamily (glueCore X) where
  acc := fun _ R => locAccFam R
  inv := fun {_ _ _} R {_} h x e {_} h' y r => elOfLocAcc R _ y (locAcc_inv (locAccOfEl R h x e) h' y r)
  acc_along := fun {_ _} h {_ _ _ _ _} hA hR => locAccFam_along h hA hR

variable {X}

/-! ## The recursor -/

section Motive

variable {p : K.P} {ℓ ℓ' : Nat} {A : GU X p ℓ} {F : KripkeFamily (glueCore X) A 0}

/-- The code of a family at an element related to the restriction of an element is the restriction of the code. -/
theorem fam_codeEq_res {ℓ₀ : Nat} (B : KripkeFamily (glueCore X) A ℓ₀) {q s : K.P} (h : K.le q p) (k : K.le s q)
    (x : ((glueCore X).S q).El ((glueCore X).resU h A)) (x' : ((glueCore X).S s).El ((glueCore X).resU (K.trans k h) A))
    (rx : Related ((glueCore X).S s) ((glueCore X).resEl k x) x') :
    ((glueCore X).S s).CodeEq ((glueCore X).resU k (B.fam h x)) (B.fam (K.trans k h) x') :=
  ((glueCore X).S s).codeEq_equiv _ |>.trans (B.nat h k x)
    (B.resp_related _ _ (Related.trans (Related.symm (Related.cast _ _)) rx))

/-- **The codes of a motive over a family of propositions**, at an element and at an element of a later stage
related to its restriction, are equal at the later stage. -/
theorem motive_eq (M : KripkeMotive (glueCore X) F ℓ') {q s : K.P} (h : K.le q p) (k : K.le s q)
    (x : ((glueCore X).S q).El ((glueCore X).resU h A)) (ax : ((glueCore X).S q).El (F.fam h x))
    (x' : ((glueCore X).S s).El ((glueCore X).resU (K.trans k h) A))
    (ax' : ((glueCore X).S s).El (F.fam (K.trans k h) x'))
    (rx : Related ((glueCore X).S s) ((glueCore X).resEl k x) x') :
    Cd.eq (M.M h x ax).code.top.code (M.M (K.trans k h) x' ax').code.top.code s k (K.refl s) :=
  Cd.eq_trans _ _ _ ((M.M h x ax).code.coh_top k)
    (M.coh h k x ax x' ax' rx (gRelated_of_prop (fam_codeEq_res F h k x x' rx) _ _))

end Motive

section Rec

variable {p : K.P} {ℓ ℓ' : Nat} {A : GU X p ℓ} {R : KripkeRelation (glueCore X) A}
  {M : KripkeMotive (glueCore X) ((glueAccFamily X).acc A R) ℓ'} (g : AccStep (glueCore X) (glueAccFamily X) R M)

/-- The proof of accessibility on a cover of a stagewise accessible element. -/
def kaccEl {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A)) (a : KAcc (glueCore X) R h x) :
    ((glueCore X).S q).El (((glueAccFamily X).acc A R).fam h x) :=
  elOfLocAcc R h x (locAcc_of_kacc a)

/-- **The values of the stagewise recursor** at an element and at an element of a later stage related to its
restriction are related, as raw elements. -/
theorem recVal_hrel {s t : K.P} (ks : K.le s p) (kt : K.le t s) (y : ((glueCore X).S s).El ((glueCore X).resU ks A))
    (ay : ((glueCore X).S s).El (((glueAccFamily X).acc A R).fam ks y)) (a : KAcc (glueCore X) R ks y)
    (y' : ((glueCore X).S t).El ((glueCore X).resU (K.trans kt ks) A))
    (ay' : ((glueCore X).S t).El (((glueAccFamily X).acc A R).fam (K.trans kt ks) y'))
    (a' : KAcc (glueCore X) R (K.trans kt ks) y')
    (ry : Related ((glueCore X).S t) ((glueCore X).resEl kt y) y') :
    HRel (M.M ks y ay).code.top (M.M (K.trans kt ks) y' ay').code.top t kt (K.refl t)
      (rs ((recVal (glueAccFamily X) g ks y a).1 ay).val kt)
      ((recVal (glueAccFamily X) g (K.trans kt ks) y' a').1 ay').val :=
  (elAlong_iff kt (A := M.M ks y ay) (A₁ := M.M (K.trans kt ks) y' ay') _ _).1
    (((recVal (glueAccFamily X) g ks y a).2 ay).nat kt _ y' ay' _
      ((recVal (glueAccFamily X) g (K.trans kt ks) y' a').2 ay') ry)

/-- The value of the stagewise recursor at a stagewise accessible element. -/
noncomputable def recAt {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A))
    (a : KAcc (glueCore X) R h x) :
    ((glueCore X).S q).El (M.M h x (kaccEl h x a)) :=
  (recVal (glueAccFamily X) g h x a).1 (kaccEl h x a)

/-- **The local value of the recursor** at a stage where the restriction of the element is stagewise accessible:
the stagewise recursor at the restriction, cast into the code of the motive at the element. -/
noncomputable def locVal {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A))
    (ax : ((glueCore X).S q).El (((glueAccFamily X).acc A R).fam h x)) {s : K.P} (k : K.le s q)
    (a : KAcc (glueCore X) R (K.trans k h) (resR (glueCore X) h k x)) : Sec.{v, u} (M.M h x ax).code.top.L s k :=
  Cd.coe X.am (M.M (K.trans k h) (resR (glueCore X) h k x) (kaccEl _ _ a)).code.top.ok (M.M h x ax).code.top.ok
    (Cd.eq_symm _ _ (motive_eq M h k x ax (resR (glueCore X) h k x) (kaccEl _ _ a) (Related.cast _ _)))
    (recAt g (K.trans k h) (resR (glueCore X) h k x) a).val (recAt g (K.trans k h) (resR (glueCore X) h k x) a).el

theorem locVal_el {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A))
    (ax : ((glueCore X).S q).El (((glueAccFamily X).acc A R).fam h x)) {s : K.P} (k : K.le s q)
    (a : KAcc (glueCore X) R (K.trans k h) (resR (glueCore X) h k x)) :
    Cd.el (M.M h x ax).code.top.code s k (locVal g h x ax k a) :=
  Cd.coe_el X.am _ _ _ _

/-- The local value is related to the stagewise recursor. -/
theorem locVal_hrel {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A))
    (ax : ((glueCore X).S q).El (((glueAccFamily X).acc A R).fam h x)) {s : K.P} (k : K.le s q)
    (a : KAcc (glueCore X) R (K.trans k h) (resR (glueCore X) h k x)) :
    HRel (M.M (K.trans k h) (resR (glueCore X) h k x) (kaccEl _ _ a)).code.top (M.M h x ax).code.top s (K.refl s) k
      (recAt g (K.trans k h) (resR (glueCore X) h k x) a).val (locVal g h x ax k a) :=
  HRel.coe X.am _ _

/-- **The local values are compatible.** -/
theorem locVal_compat {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A))
    (ax : ((glueCore X).S q).El (((glueAccFamily X).acc A R).fam h x)) {s : K.P} (k : K.le s q)
    (a : KAcc (glueCore X) R (K.trans k h) (resR (glueCore X) h k x)) {t : K.P} (kt : K.le t s)
    (a' : KAcc (glueCore X) R (K.trans (K.trans kt k) h) (resR (glueCore X) h (K.trans kt k) x)) :
    Cd.rel (M.M h x ax).code.top.code (M.M h x ax).code.top.code t (K.trans kt k) (K.trans kt k)
      (rs (locVal g h x ax k a) kt) (locVal g h x ax (K.trans kt k) a') :=
  ((((locVal_hrel g h x ax k a).symm.mono t kt).trans
    (recVal_hrel g (K.trans k h) kt (resR (glueCore X) h k x) (kaccEl _ _ a) a (resR (glueCore X) h (K.trans kt k) x)
      (kaccEl _ _ a') a' (resEl_resR (glueCore X) h k kt x))).trans (locVal_hrel g h x ax (K.trans kt k) a')).2

/-- The amalgamation of the local values over the cover where the element is stagewise accessible. -/
noncomputable def glueRecGl {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A))
    (ax : ((glueCore X).S q).El (((glueAccFamily X).acc A R).fam h x)) :
    {y : Sec.{v, u} (M.M h x ax).code.top.L q (K.refl q) // Cd.el (M.M h x ax).code.top.code q (K.refl q) y ∧
      ∀ s (k : K.le s q) (m : (Loc.toCover (locAccOfEl R h x ax)).C s k),
        Cd.rel (M.M h x ax).code.top.code (M.M h x ax).code.top.code s k k
          (locVal g h x ax k (m.2 s (K.refl s))) (rs y k)} :=
  Cd.elGl X.am (M.M h x ax).code.top.ok q (K.refl q) (Loc.toCover (locAccOfEl R h x ax))
    (fun s k m => locVal g h x ax k (m.2 s (K.refl s)))
    (fun s k m => locVal_el g h x ax k (m.2 s (K.refl s)))
    (fun s k m t kt m' => locVal_compat g h x ax k (m.2 s (K.refl s)) kt (m'.2 t (K.refl t)))

/-- **The recursor of accessibility on a cover**: the amalgamation of the stagewise recursors on the cover where
the element is stagewise accessible. -/
noncomputable def glueRec {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A))
    (ax : ((glueCore X).S q).El (((glueAccFamily X).acc A R).fam h x)) : ((glueCore X).S q).El (M.M h x ax) :=
  ⟨(glueRecGl g h x ax).1, (glueRecGl g h x ax).2.1⟩

/-- **The characterisation of the recursor**: at every later stage where an element related to the restriction of
`x` is stagewise accessible, the restriction of the recursor is the stagewise recursor. -/
theorem glueRec_spec {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A))
    (ax : ((glueCore X).S q).El (((glueAccFamily X).acc A R).fam h x)) {s : K.P} (k : K.le s q)
    (x' : ((glueCore X).S s).El ((glueCore X).resU (K.trans k h) A))
    (ax' : ((glueCore X).S s).El (((glueAccFamily X).acc A R).fam (K.trans k h) x'))
    (a : KAcc (glueCore X) R (K.trans k h) x')
    (rx : Related ((glueCore X).S s) ((glueCore X).resEl k x) x') :
    HRel (M.M h x ax).code.top (M.M (K.trans k h) x' ax').code.top s k (K.refl s)
      (rs (glueRec g h x ax).val k) ((recVal (glueAccFamily X) g (K.trans k h) x' a).1 ax').val := by
  refine HRel.loc (Loc.mono (fun t kt Hm => Hm.elim fun m => ?_)
    (Loc.cover (Loc.toCover (locAccOfEl R h x ax)) k))
  have at' : KAcc (glueCore X) R (K.trans (K.trans kt k) h) (resR (glueCore X) h (K.trans kt k) x) := m.2 t (K.refl t)
  have ry : Related ((glueCore X).S t) ((glueCore X).resEl kt x') (resR (glueCore X) h (K.trans kt k) x) :=
    Related.trans ((glueCore X).resEl_related kt (Related.symm rx))
      (Related.trans ((glueCore X).resEl_trans_related k kt x) (Related.cast _ _))
  have r1 : HRel (M.M h x ax).code.top (M.M h x ax).code.top t (K.trans kt k) (K.trans kt k)
      (locVal g h x ax (K.trans kt k) at') (rs (glueRec g h x ax).val (K.trans kt k)) :=
    ⟨Cd.ok_refl _ (M.M h x ax).code.top.ok _ _, (glueRecGl g h x ax).2.2 t (K.trans kt k) m⟩
  have r2 := locVal_hrel g h x ax (K.trans kt k) at'
  have r3 := recVal_hrel g (K.trans k h) kt x' ax' a (resR (glueCore X) h (K.trans kt k) x) (kaccEl _ _ at') at' ry
  exact r1.symm.trans (r2.symm.trans r3.symm)

/-- The recursor at a stagewise accessible element is related to every value of the graph of the recursor. -/
theorem glueRec_graph {s : K.P} (k : K.le s p) (y : ((glueCore X).S s).El ((glueCore X).resU k A))
    (ay : ((glueCore X).S s).El (((glueAccFamily X).acc A R).fam k y)) (a : KAcc (glueCore X) R k y)
    (w : ((glueCore X).S s).El (M.M k y ay)) (Hw : RecGraph (glueAccFamily X) g k y ay w) :
    Related ((glueCore X).S s) (glueRec g k y ay) w :=
  Related.trans
    ((related_iff (A := M.M k y ay) (B := M.M k y ay) _ _).2
      (glueRec_spec g k y ay (K.refl s) y ay a ((glueCore X).resEl_refl_related y)))
    (RecGraph.unique ((recVal (glueAccFamily X) g k y a).2 ay) Hw)

/-- **The recursor is natural along restriction.** -/
theorem glueRec_res {q s : K.P} (h : K.le q p) (h' : K.le s q) (x : ((glueCore X).S q).El ((glueCore X).resU h A))
    (ax : ((glueCore X).S q).El (((glueAccFamily X).acc A R).fam h x))
    (x' : ((glueCore X).S s).El ((glueCore X).resU (K.trans h' h) A))
    (ax' : ((glueCore X).S s).El (((glueAccFamily X).acc A R).fam (K.trans h' h) x'))
    (rx : Related ((glueCore X).S s) ((glueCore X).resEl h' x) x') :
    Related ((glueCore X).S s) ((glueCore X).resEl h' (glueRec g h x ax)) (glueRec g (K.trans h' h) x' ax') := by
  refine (elAlong_iff h' (A := M.M h x ax) (A₁ := M.M (K.trans h' h) x' ax') _ _).2
    (HRel.loc (Loc.mono (fun t kt a => ?_) (locAccOfEl R (K.trans h' h) x' ax')))
  have rx1 : Related ((glueCore X).S t) ((glueCore X).resEl (K.trans kt h') x)
      (resR (glueCore X) (K.trans h' h) kt x') :=
    Related.trans (Related.symm ((glueCore X).resEl_trans_related h' kt x))
      (Related.trans ((glueCore X).resEl_related kt rx) (Related.cast _ _))
  have r1 := glueRec_spec g h x ax (K.trans kt h') (resR (glueCore X) (K.trans h' h) kt x') (kaccEl _ _ a) a rx1
  have r2 := glueRec_spec g (K.trans h' h) x' ax' kt (resR (glueCore X) (K.trans h' h) kt x') (kaccEl _ _ a) a
    (Related.cast _ _)
  exact r1.trans r2.symm

/-- **The computation rule**: the recursor is the step at the recursive calls. -/
theorem glueRec_step {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A))
    (ax : ((glueCore X).S q).El (((glueAccFamily X).acc A R).fam h x))
    (ih : AccHyps (glueCore X) (glueAccFamily X) R M h x)
    (hih : ∀ {s : K.P} (h' : K.le s q) (y : ((glueCore X).S s).El ((glueCore X).resU (K.trans h' h) A))
      (r : ((glueCore X).S s).El (R.rel (K.trans h' h) y (resR (glueCore X) h h' x)))
      (ay : ((glueCore X).S s).El (((glueAccFamily X).acc A R).fam (K.trans h' h) y)),
      ((glueCore X).S s).Eqv _ (ih.f h' y r ay) (glueRec g (K.trans h' h) y ay)) :
    ((glueCore X).S q).Eqv _ (glueRec g h x ax) (g.f h x ax ih) := by
  refine (HRel.loc (a := (M.M h x ax).code.top) (b := (M.M h x ax).code.top) (h := K.refl q) (h' := K.refl q)
    (Loc.mono (fun t kt a => ?_) (locAccOfEl R h x ax))).2
  have r1 := glueRec_spec g h x ax kt (resR (glueCore X) h kt x) (kaccEl _ _ a) a (Related.cast _ _)
  have r2 := (elAlong_iff kt (A := M.M h x ax) (A₁ := M.M (K.trans kt h) (resR (glueCore X) h kt x) (kaccEl _ _ a))
    (g.f h x ax ih) ((recVal (glueAccFamily X) g (K.trans kt h) (resR (glueCore X) h kt x) a).1 (kaccEl _ _ a))).1
    (RecGraph.of_step ih ((recVal (glueAccFamily X) g (K.trans kt h) (resR (glueCore X) h kt x) a).2 (kaccEl _ _ a))
      (Related.cast _ _) (fun h'' y r ay r' w Hw =>
        Related.trans (Related.of_eqv (hih (K.trans h'' kt) y r ay))
          (glueRec_graph g _ y ay (KAcc.inv a h'' y r') w Hw)))
  exact r1.trans r2.symm

end Rec

/-- **The recursor respects the relations along an arrow of stages.** -/
theorem glueRec_along {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} {A : GU X p ℓ} {A₁ : GU X q ℓ}
    {R : KripkeRelation (glueCore X) A} {R₁ : KripkeRelation (glueCore X) A₁}
    {M : KripkeMotive (glueCore X) ((glueAccFamily X).acc A R) ℓ'}
    {M₁ : KripkeMotive (glueCore X) ((glueAccFamily X).acc A₁ R₁) ℓ'} {g : AccStep (glueCore X) (glueAccFamily X) R M}
    {g₁ : AccStep (glueCore X) (glueAccFamily X) R₁ M₁}
    (hg : AccStepAlong (glueCore X) (glueAccFamily X) h g g₁) {s : K.P} (h' : K.le s q)
    (x : ((glueCore X).S s).El ((glueCore X).resU (K.trans h' h) A))
    (ax : ((glueCore X).S s).El (((glueAccFamily X).acc A R).fam (K.trans h' h) x))
    (x₁ : ((glueCore X).S s).El ((glueCore X).resU h' A₁))
    (ax₁ : ((glueCore X).S s).El (((glueAccFamily X).acc A₁ R₁).fam h' x₁)) (rx : Related ((glueCore X).S s) x x₁) :
    Related ((glueCore X).S s) (glueRec g (K.trans h' h) x ax) (glueRec g₁ h' x₁ ax₁) := by
  refine (related_iff (A := M.M (K.trans h' h) x ax) (B := M₁.M h' x₁ ax₁) _ _).2
    (HRel.loc (Loc.mono (fun t kt a => ?_)
      (Loc.and (locAccOfEl R (K.trans h' h) x ax) (locAccOfEl R₁ h' x₁ ax₁))))
  have r1 := glueRec_spec g (K.trans h' h) x ax kt (resR (glueCore X) (K.trans h' h) kt x) (kaccEl _ _ a.1) a.1
    (Related.cast _ _)
  have r2 := glueRec_spec g₁ h' x₁ ax₁ kt (resR (glueCore X) h' kt x₁) (kaccEl _ _ a.2) a.2 (Related.cast _ _)
  have r3 := (related_iff
    (A := M.M (K.trans kt (K.trans h' h)) (resR (glueCore X) (K.trans h' h) kt x) (kaccEl _ _ a.1))
    (B := M₁.M (K.trans kt h') (resR (glueCore X) h' kt x₁) (kaccEl _ _ a.2)) _ _).1
    (RecGraph.along h hg
      ((recVal (glueAccFamily X) g (K.trans kt (K.trans h' h)) (resR (glueCore X) (K.trans h' h) kt x) a.1).2
        (kaccEl _ _ a.1))
      (K.trans kt h') (resR (glueCore X) h' kt x₁) (kaccEl _ _ a.2) _
      ((recVal (glueAccFamily X) g₁ (K.trans kt h') (resR (glueCore X) h' kt x₁) a.2).2 (kaccEl _ _ a.2))
      (resR_congr (glueCore X) kt rx))
  exact (r1.trans r3).trans r2.symm

variable (X)

/-- **The closure of stagewise accessibility under covers has the recursor into every level**, for an arbitrary
topology. The introduction rule is not used. -/
noncomputable def glueAccRec : AccRec (glueCore X) (glueAccFamily X) where
  accRec := fun {_ _ _ _} _ _ g {_} h x ax => glueRec g h x ax
  accRec_res := fun {_ _ _ _} _ _ g {_ _} h h' x ax x' ax' rx => glueRec_res g h h' x ax x' ax' rx
  accRec_step := fun {_ _ _ _} _ _ g {_} h x ax ih hih => glueRec_step g h x ax ih hih
  accRec_along := fun {_ _} h {_ _ _ _ _ _ _ _ _ _} _ _ _ hg {_} h' x ax x₁ ax₁ rx =>
    glueRec_along h hg h' x ax x₁ ax₁ rx

/-! ## The introduction rule: the shift -/

/-- **The shift**: an element all of whose predecessors, at all later stages, are accessible on a cover is
accessible on a cover. This is the introduction rule of the family `glueAccFamily X` (`shift_iff_intro`). -/
def Shift : Prop :=
  ∀ {p : K.P} {ℓ : Nat} {A : GU X p ℓ} (R : KripkeRelation (glueCore X) A) {q : K.P} (h : K.le q p)
    (x : ((glueCore X).S q).El ((glueCore X).resU h A)),
    (∀ {s : K.P} (h' : K.le s q) (y : ((glueCore X).S s).El ((glueCore X).resU (K.trans h' h) A)),
      ((glueCore X).S s).El (R.rel (K.trans h' h) y (resR (glueCore X) h h' x)) →
      Loc s (fun _ kt => KAcc (glueCore X) R (K.trans kt (K.trans h' h)) (resR (glueCore X) (K.trans h' h) kt y))) →
    Loc q (fun _ kt => KAcc (glueCore X) R (K.trans kt h) (resR (glueCore X) h kt x))

/-- The introduction rule of accessibility for the family `glueAccFamily X`, as a proposition. -/
def AccIntro : Prop :=
  ∀ {p : K.P} {ℓ : Nat} {A : GU X p ℓ} (R : KripkeRelation (glueCore X) A) {q : K.P} (h : K.le q p)
    (x : ((glueCore X).S q).El ((glueCore X).resU h A)),
    (∀ {s : K.P} (h' : K.le s q) (y : ((glueCore X).S s).El ((glueCore X).resU (K.trans h' h) A)),
      ((glueCore X).S s).El (R.rel (K.trans h' h) y (resR (glueCore X) h h' x)) →
      Nonempty (((glueCore X).S s).El (((glueAccFamily X).acc A R).fam (K.trans h' h) y))) →
    Nonempty (((glueCore X).S q).El (((glueAccFamily X).acc A R).fam h x))

variable {X}

/-- **The shift is the introduction rule** of the closure of stagewise accessibility under covers. -/
theorem shift_iff_intro : Shift X ↔ AccIntro X :=
  ⟨fun hS {_ _ _} R {_} h x H =>
      ⟨elOfLocAcc R h x (hS R h x fun h' y r => (H h' y r).elim fun e => locAccOfEl R _ y e)⟩,
    fun hI {_ _ _} R {_} h x H =>
      (hI R h x fun h' y r => ⟨elOfLocAcc R _ y (H h' y r)⟩).elim fun e => locAccOfEl R h x e⟩

/-- An introduction rule for the family `glueAccFamily X`, as an operation, gives the shift. -/
theorem shift_of_former (F : AccFormer (glueCore X)) (hF : F.toAccFamily = glueAccFamily X) : Shift X := by
  cases F with
  | mk F intro =>
    cases hF
    exact fun {_ _ _} R {_} h x H =>
      locAccOfEl R h x (intro R h x fun h' y r => elOfLocAcc R _ y (H h' y r))

variable (X)

/-- **Under the shift, the closure of stagewise accessibility under covers is a former of accessibility.** -/
def glueAccFormer (hS : Shift X) : AccFormer (glueCore X) where
  toAccFamily := glueAccFamily X
  intro := fun {_ _ _} R {_} h x H => elOfLocAcc R h x (hS R h x fun h' y r => locAccOfEl R _ y (H h' y r))

/-- **Under the shift, the sheaf model has accessibility with the recursor into every level.** -/
noncomputable def glueFullAcc (hS : Shift X) : FullAcc (glueCore X) :=
  FullAcc.ofRec (glueAccFormer X hS) (glueAccRec X)

/-- **If stagewise accessibility is local, the shift holds.** -/
theorem shift_of_kacc_local
    (hloc : ∀ {p : K.P} {ℓ : Nat} {A : GU X p ℓ} (R : KripkeRelation (glueCore X) A) {q : K.P} (h : K.le q p)
      (x : ((glueCore X).S q).El ((glueCore X).resU h A)),
      Loc q (fun _ k => KAcc (glueCore X) R (K.trans k h) (resR (glueCore X) h k x)) → KAcc (glueCore X) R h x) :
    Shift X :=
  fun {_ _ _} R {_} h x H => locAcc_of_kacc (KAcc.intro h x fun h' y r => hloc R _ y (H h' y r))

variable {X}

/-- If stagewise accessibility is local, accessibility on a cover is stagewise accessibility. -/
theorem locAcc_iff_kacc {p : K.P} {ℓ : Nat} {A : GU X p ℓ} {R : KripkeRelation (glueCore X) A}
    (hloc : ∀ {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A)),
      Loc q (fun _ k => KAcc (glueCore X) R (K.trans k h) (resR (glueCore X) h k x)) → KAcc (glueCore X) R h x)
    {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A)) :
    LocAcc R h x ↔ KAcc (glueCore X) R h x :=
  ⟨hloc h x, locAcc_of_kacc⟩

variable (X)

/-- **If truth on a cover gives truth at the stage, the shift holds.** -/
theorem shift_of_loc_refl (hT : ∀ {q : K.P} (G : ∀ s, K.le s q → Prop), Loc q G → G q (K.refl q)) : Shift X :=
  shift_of_kacc_local X fun {_ _ _} R {_} h x H =>
    KAcc.of_related (hT (fun _ k => KAcc (glueCore X) R (K.trans k h) (resR (glueCore X) h k x)) H)
      (resR_refl (glueCore X) h x)

variable {X}

/-! ## Comparison with the least admissible family -/

/-- Under the shift, accessibility on a cover is an admissible family. -/
theorem locAcc_adm (hS : Shift X) {p : K.P} {ℓ : Nat} {A : GU X p ℓ} (R : KripkeRelation (glueCore X) A) :
    AccAdm (glueCore X) R (fun _ h x => LocAcc R h x) where
  mono := fun _ h' _ x' H r => locAcc_mono H h' x' r
  loc := fun _ _ H => locAcc_loc H
  step := fun h x H => hS R h x H

/-- **Under the shift, accessibility on a cover is the least admissible family.** Without the shift it is
contained in it (`accCl_of_loc_kacc`). -/
theorem locAcc_iff_accCl (hS : Shift X) {p : K.P} {ℓ : Nat} {A : GU X p ℓ} (R : KripkeRelation (glueCore X) A) {q : K.P}
    (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A)) : LocAcc R h x ↔ AccCl (glueCore X) R q h x :=
  ⟨fun H => accCl_of_loc_kacc H, fun a => a _ (locAcc_adm hS R)⟩

/-- Conversely, if accessibility on a cover contains the least admissible family, the shift holds. -/
theorem shift_of_accCl
    (H : ∀ {p : K.P} {ℓ : Nat} {A : GU X p ℓ} (R : KripkeRelation (glueCore X) A) {q : K.P} (h : K.le q p)
      (x : ((glueCore X).S q).El ((glueCore X).resU h A)), AccCl (glueCore X) R q h x → LocAcc R h x) : Shift X :=
  fun {_ _ _} R {_} h x Hs => H R h x ((accCl_adm (glueCore X) R).step h x fun h' y r => accCl_of_loc_kacc (Hs h' y r))

end Glue

/-! ## The trivial topology -/

section Triv

attribute [local instance] Sheaf.Glue.Checks.triv

/-- **For the trivial topology the shift holds.** -/
theorem shift_triv {K : BasePreorder.{v}} (X : Glue.Level.{v, u} K) : Shift X :=
  shift_of_loc_refl X fun _ H => H _ (K.refl _)

end Triv

end SheafModel
