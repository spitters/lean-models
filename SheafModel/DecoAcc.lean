/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.TowerCore
import SheafModel.FullModel

/-!
# Accessibility on the core of named codes

Let `D : Deco C` be names for the codes of a Kripke core `C`, such that every proposition has a name
(`nm0 : ∀ A : (C.S p).U 0, D.Nm p 0 A`). The elements, the relations, the casts and the restrictions of `D.core` are
those of `C` on the first component by definition. So accessibility of `C` is accessibility of `D.core`:

* `Deco.famOfFst0`: a family of propositions of `C` over the first component of a named code, as a family of
  propositions of `D.core`;
* `Deco.accFamily`, `Deco.accFormer`: the family of accessibility, with its inversion and its introduction rule;
* `Deco.motFst`, `Deco.hypsFst`, `Deco.hypsOfFst`, `Deco.stepFst`: the motive, the induction hypotheses and the step
  of the recursor of `D.core`, as those of `C`;
* `Deco.accRec`, `Deco.accProp`, `Deco.fullAcc`: the recursor into every level, the induction principle into the
  propositions, and both together with the former;
* `Deco.accFormerOfCore`: when every code has a name, the introduction rule of a former of `D.core` over
  `D.accFamily nm0 F` is an introduction rule for `F`.
-/

set_option autoImplicit false

universe v w

namespace SheafModel

open Sheaf

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K} (D : Deco C)
  (nm0 : ∀ {p : K.P} (A : (C.S p).U 0), D.Nm p 0 A)

/-! ## Families of propositions and relations -/

/-- The family of propositions of named codes of a family of propositions over the first component. -/
def Deco.famOfFst0 {p : K.P} {ℓ : Nat} {A : (D.core.S p).U ℓ} (F : KripkeFamily C A.1 0) :
    KripkeFamily D.core A 0 where
  fam := fun h x => ⟨F.fam h x, nm0 _⟩
  resp := fun {_} h {_ _} r => F.resp h r
  nat := fun h h' x => F.nat h h' x

/-- The family of the first components of `D.famOfFst0 nm0 F` is `F`. -/
theorem Deco.famFst_famOfFst0 {p : K.P} {ℓ : Nat} {A : (D.core.S p).U ℓ} (F : KripkeFamily C A.1 0) :
    D.famFst (D.famOfFst0 nm0 F) = F :=
  rfl

/-- The relation on a named code of a relation on its first component. -/
def Deco.relOfFst {p : K.P} {ℓ : Nat} {A : (D.core.S p).U ℓ} (R : KripkeRelation C A.1) :
    KripkeRelation D.core A where
  rel := fun h x y => ⟨R.rel h x y, nm0 _⟩
  coh := fun h h' x y x' y' r r' => R.coh h h' x y x' y' r r'

/-- The relation of the first components of `D.relOfFst nm0 R` is `R`. -/
theorem Deco.relFst_relOfFst {p : K.P} {ℓ : Nat} {A : (D.core.S p).U ℓ} (R : KripkeRelation C A.1) :
    D.relFst (D.relOfFst nm0 R) = R :=
  rfl

/-! ## The family and the former -/

/-- **The family of accessibility of the named codes**: that of the codes at the first component. -/
def Deco.accFamily (F : AccFamily C) : AccFamily D.core where
  acc := fun A R => D.famOfFst0 nm0 (F.acc A.1 (D.relFst R))
  inv := fun {_ _ _} R {_} h x ax {_} h' y r => F.inv (D.relFst R) h x ax h' y r
  acc_along := fun {_ _} h {_ _ _ _ _} hA hR => F.acc_along h hA hR

/-- **The former of accessibility of the named codes.** -/
def Deco.accFormer (F : AccFormer C) : AccFormer D.core where
  toAccFamily := D.accFamily nm0 F.toAccFamily
  intro := fun {_ _ _} R {_} h x ih => F.intro (D.relFst R) h x ih

/-- The underlying family of `D.accFormer nm0 F`. -/
theorem Deco.accFormer_toAccFamily (F : AccFormer C) :
    (D.accFormer nm0 F).toAccFamily = D.accFamily nm0 F.toAccFamily :=
  rfl

/-! ## The data of the recursor -/

section Rec

variable {D} {nm0} {F : AccFamily C} {p : K.P} {ℓ ℓ' : Nat} {A : (D.core.S p).U ℓ} {R : KripkeRelation D.core A}

/-- The motive of the codes of a motive of the named codes over accessibility. -/
def Deco.motFst (M : KripkeMotive D.core ((D.accFamily nm0 F).acc A R) ℓ') :
    KripkeMotive C (F.acc A.1 (D.relFst R)) ℓ' where
  M := fun h x ax => (M.M h x ax).1
  coh := fun h h' x ax x' ax' r r' => M.coh h h' x ax x' ax' r r'

variable {M : KripkeMotive D.core ((D.accFamily nm0 F).acc A R) ℓ'}

/-- The induction hypotheses of the named codes, as those of the codes. -/
def Deco.hypsFst {q : K.P} {h : K.le q p} {x : (D.core.S q).El (D.core.resU h A)}
    (ih : AccHyps D.core (D.accFamily nm0 F) R M h x) :
    AccHyps C F (D.relFst R) (Deco.motFst M) h x where
  f := fun h' y r ay => ih.f h' y r ay
  coh := fun h' h'' y r ay y' r' ay' e => ih.coh h' h'' y r ay y' r' ay' e

/-- The induction hypotheses of the codes, as those of the named codes. -/
def Deco.hypsOfFst {q : K.P} {h : K.le q p} {x : (D.core.S q).El (D.core.resU h A)}
    (ih : AccHyps C F (D.relFst R) (Deco.motFst M) h x) :
    AccHyps D.core (D.accFamily nm0 F) R M h x where
  f := fun h' y r ay => ih.f h' y r ay
  coh := fun h' h'' y r ay y' r' ay' e => ih.coh h' h'' y r ay y' r' ay' e

/-- The step of the named codes, as a step of the codes. -/
def Deco.stepFst (g : AccStep D.core (D.accFamily nm0 F) R M) :
    AccStep C F (D.relFst R) (Deco.motFst M) where
  f := fun h x ax ih => g.f h x ax (Deco.hypsOfFst ih)
  coh := fun h h' x ax ih x' ax' ih' e hih =>
    g.coh h h' x ax (Deco.hypsOfFst ih) x' ax' (Deco.hypsOfFst ih') e hih

end Rec

/-! ## The recursor -/

/-- **The recursor of accessibility of the named codes**: that of the codes, at the motive and the step of the
first components. -/
def Deco.accRec (F : AccFamily C) (r : AccRec C F) : AccRec D.core (D.accFamily nm0 F) where
  accRec := fun {_ _ _ _} R M g {_} h x ax => r.accRec (D.relFst R) (Deco.motFst M) (Deco.stepFst g) h x ax
  accRec_res := fun {_ _ _ _} R M g {_ _} h h' x ax x' ax' e =>
    r.accRec_res (D.relFst R) (Deco.motFst M) (Deco.stepFst g) h h' x ax x' ax' e
  accRec_step := fun {_ _ _ _} R M g {_} h x ax ih hih =>
    r.accRec_step (D.relFst R) (Deco.motFst M) (Deco.stepFst g) h x ax (Deco.hypsFst ih) hih
  accRec_along := fun {_ _} h {_ _ _ _ _ _ _ _ g g₁} hA hR hM hg {_} h' x ax x₁ ax₁ e =>
    r.accRec_along h (g := Deco.stepFst g) (g₁ := Deco.stepFst g₁) hA hR hM
      (fun h' x ax ih x₁ ax₁ ih₁ e hih =>
        hg h' x ax (Deco.hypsOfFst ih) x₁ ax₁ (Deco.hypsOfFst ih₁) e hih)
      h' x ax x₁ ax₁ e

/-- **Accessibility of the named codes with the induction principle into the propositions.** -/
def Deco.accProp (F : AccProp C) : AccProp D.core where
  toAccFormer := D.accFormer nm0 F.toAccFormer
  accInd := fun {_ _ _} R M step {_} h x ax => F.accInd (D.relFst R) (D.famFst M) step h x ax

/-- The underlying family of `D.accProp nm0 F`. -/
theorem Deco.accProp_toAccFamily (F : AccProp C) :
    (D.accProp nm0 F).toAccFamily = D.accFamily nm0 F.toAccFamily :=
  rfl

/-- **Accessibility of the named codes with the recursor into every level.** -/
def Deco.fullAcc (F : FullAcc C) : FullAcc D.core :=
  FullAcc.ofRec (D.accFormer nm0 F.toAccFormer) (D.accRec nm0 F.toAccFamily F.toAccRec)

/-- The underlying family of `D.fullAcc nm0 F`. -/
theorem Deco.fullAcc_toAccFamily (F : FullAcc C) :
    (D.fullAcc nm0 F).toAccFamily = D.accFamily nm0 F.toAccFamily :=
  rfl

/-- The recursor of `D.fullAcc nm0 F`. -/
theorem Deco.fullAcc_toAccRec (F : FullAcc C) :
    (D.fullAcc nm0 F).toAccRec = D.accRec nm0 F.toAccFamily F.toAccRec :=
  rfl

/-! ## The introduction rule, back to the codes -/

/-- The introduction rule of `F` from an introduction rule of `D.accFamily nm0 F`, when every code has a name. -/
def Deco.introOfCore (nm : ∀ {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ), D.Nm p ℓ A) (F : AccFamily C)
    (G : AccFormer D.core) (hG : G.toAccFamily = D.accFamily nm0 F) {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ}
    (R : KripkeRelation C A) {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A))
    (ih : ∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU (K.trans h' h) A)),
      (C.S s).El (R.rel (K.trans h' h) y (resR C h h' x)) → (C.S s).El ((F.acc A R).fam (K.trans h' h) y)) :
    (C.S q).El ((F.acc A R).fam h x) := by
  cases G with
  | mk G' intro =>
    cases hG
    exact intro (A := ⟨A, nm A⟩) (D.relOfFst nm0 R) h x ih

/-- **A former of accessibility of the codes from one of the named codes** over `D.accFamily nm0 F`, when every code
has a name. -/
def Deco.accFormerOfCore (nm : ∀ {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ), D.Nm p ℓ A) (F : AccFamily C)
    (G : AccFormer D.core) (hG : G.toAccFamily = D.accFamily nm0 F) : AccFormer C where
  toAccFamily := F
  intro := fun {_ _ _} R {_} h x ih => D.introOfCore nm0 nm F G hG R h x ih

/-- The underlying family of `D.accFormerOfCore nm0 nm F G hG`. -/
theorem Deco.accFormerOfCore_toAccFamily (nm : ∀ {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ), D.Nm p ℓ A)
    (F : AccFamily C) (G : AccFormer D.core) (hG : G.toAccFamily = D.accFamily nm0 F) :
    (D.accFormerOfCore nm0 nm F G hG).toAccFamily = F :=
  rfl

end SheafModel
