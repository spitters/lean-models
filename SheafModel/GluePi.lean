/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueFamily
import Sheaf.Glue.UniverseLaws
import Sheaf.Glue.PiOps

/-!
# Dependent products of the sheaf model

The Kripke core of the sheaf model over a level of the universe of sheaves with gluing (`glueCore X`) has dependent
products from every level into every level (`SheafModel.FullPi`).

* Into the propositions (`piProp`): the product of a family of closed sieves over a code is the closed sieve of the
  stages below which every value of the family holds. It is a proposition for a domain of any level.
* Into a positive level (`piSec`): the section of the product codes of the universe (`piCd`) of the restrictions of
  the family. Its coherence is the congruence of the product former (`Cd.pi_congr`).
* `gPi` puts the two cases together by cases on the level of the family; `gLam` and `gApp` are abstraction and
  application. A function into a positive level is the raw element `funRaw` of the product, and the application of
  an element of the product is `funOf`.
* `gPi_holds`, `gPi_code_succ`, `gPi_top_succ`, `gLam_val_succ`, `gApp_succ` describe the result.
* `glueFullPi X : FullPi (glueCore X)`.
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u} K}

/-! ## The level of a product into a positive level -/

/-- The level of a product into a positive level is positive. -/
theorem one_le_imax_succ (ℓ ℓ' : Nat) : 1 ≤ TypeTheory.imax ℓ (ℓ' + 1) := by
  have H : ∀ d : Decidable (ℓ ≤ ℓ' + 1), 1 ≤ @ite Nat (ℓ ≤ ℓ' + 1) d (ℓ' + 1) ℓ := by
    intro d
    cases d with
    | isTrue _ => exact Nat.succ_le_succ (Nat.zero_le ℓ')
    | isFalse hn =>
      cases ℓ with
      | zero => exact absurd (Nat.zero_le (ℓ' + 1)) hn
      | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
  exact H _

/-! ## The codes -/

section Code

variable {p : K.P} {ℓ : Nat}

/-- **The product of a family of propositions**: the closed sieve of the stages below which every value of the
family holds. -/
def piProp (A : GU X p ℓ) (B : KripkeFamily (glueCore X) A 0) : GProp.{v, u} p where
  P := fun q h => ∀ s (k : K.le s q) (y : GEl (A.code.res (K.trans k h))),
    (B.fam (K.trans k h) y).Holds s (K.refl s)
  mono := fun _ _ H _ k t kt y => H t (K.trans kt k) y
  closed := fun _ h H s k y => (B.fam (K.trans k h) y).prop.closed s (K.refl s)
    (Loc.mono (fun t kt Pt => (fam_holds B (K.trans k h) (K.trans kt (K.trans k h)) kt y (gResEl kt y)
        (gResEl_hrel kt y)).2 (Pt t (K.refl t) (gResEl kt y)))
      (Loc.res H s k))

/-- **The product of a family of codes**, as a section of codes: at a later stage, the product code of the
universe of the restriction of the family. -/
def piSec {ℓ' : Nat} (A : GU X p ℓ) (B : KripkeFamily (glueCore X) A ℓ') : GCode X p where
  sec := fun _ k => ⟨_, piCd (B.sub k), piCd_ok (B.sub k)⟩
  coh := fun _ k _ kt => Cd.pi_congr X.am (piCd_ok (B.sub k)) (piCd_ok (B.sub (K.trans kt k)))
    ((A.res k).code.coh_top kt)
    (fam_along (A := A.res k) (A₁ := A.res (K.trans kt k)) ((A.res k).code.coh_top kt) (B.sub_along k kt))

/-- **The product of the sheaf model**, by cases on the level of the family: into level `0` the closed sieve
`piProp`, into a positive level the section `piSec`. The level of the result is a phantom index. -/
def gPi : (ℓ' : Nat) → {ℓ'' : Nat} → ℓ'' = TypeTheory.imax ℓ ℓ' → (A : GU X p ℓ) →
    KripkeFamily (glueCore X) A ℓ' → GU X p ℓ''
  | 0, _, _, A, B => ⟨(piProp A B).toCode X, fun _ => ⟨piProp A B, rfl⟩⟩
  | ℓ' + 1, _, e, A, B => GU.ofCode (e ▸ one_le_imax_succ ℓ ℓ') (piSec A B)

/-- The product into level `0` holds at a later stage when every value of the family holds below it. -/
theorem gPi_holds (e : 0 = TypeTheory.imax ℓ 0) (A : GU X p ℓ) (B : KripkeFamily (glueCore X) A 0) (q : K.P)
    (h : K.le q p) :
    (gPi 0 e A B).Holds q h ↔ ∀ s (k : K.le s q) (y : GEl (A.code.res (K.trans k h))),
      (B.fam (K.trans k h) y).Holds s (K.refl s) :=
  Iff.rfl

/-- The section of codes of the product into level `0`, for every index of the level of the result. -/
theorem gPi_code_zero {ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ 0) (A : GU X p ℓ)
    (B : KripkeFamily (glueCore X) A 0) : (gPi 0 e A B).code = (piProp A B).toCode X :=
  rfl

/-- The section of codes of the product into a positive level. -/
theorem gPi_code_succ {ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ (ℓ' + 1)) (A : GU X p ℓ)
    (B : KripkeFamily (glueCore X) A (ℓ' + 1)) : (gPi (ℓ' + 1) e A B).code = piSec A B :=
  rfl

/-- The code at the stage of the product into a positive level is the product code of the family. -/
theorem gPi_top_succ {ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ (ℓ' + 1)) (A : GU X p ℓ)
    (B : KripkeFamily (glueCore X) A (ℓ' + 1)) :
    (gPi (ℓ' + 1) e A B).code.top = ⟨_, piCd B, piCd_ok B⟩ :=
  rfl

/-- The member at a later stage of the product into a positive level is the product code of the restricted
family. -/
theorem gPi_sec_succ {ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ (ℓ' + 1)) (A : GU X p ℓ)
    (B : KripkeFamily (glueCore X) A (ℓ' + 1)) {s : K.P} (k : K.le s p) :
    (gPi (ℓ' + 1) e A B).code.sec s k = ⟨_, piCd (B.sub k), piCd_ok (B.sub k)⟩ :=
  rfl

end Code

/-! ## Abstraction and application -/

section Ops

variable {p : K.P} {ℓ : Nat}

/-- The function into a family of propositions all of whose values hold. -/
def gAppProp {A : GU X p ℓ} (B : KripkeFamily (glueCore X) A 0) (H : (piProp A B).P p (K.refl p)) :
    KripkeFunction (glueCore X) A B where
  f := fun {q} h y => (B.fam h y).proof (H q h y)
  resp := fun {_} _ {_ _} _ => (glueCore X).prop_irrel _ _
  nat := fun {_ _} _ _ _ => (glueCore X).prop_irrel _ _

/-- **Abstraction.** -/
def gLam : (ℓ' : Nat) → {ℓ'' : Nat} → (e : ℓ'' = TypeTheory.imax ℓ ℓ') → {A : GU X p ℓ} →
    {B : KripkeFamily (glueCore X) A ℓ'} → KripkeFunction (glueCore X) A B → GEl (gPi ℓ' e A B).code
  | 0, _, _, A, B, f => (piProp A B).elem (X := X) (fun _ k y => GU.holds_of_el _ (f.f k y))
  | _ + 1, _, _, _, _, f => ⟨funRaw f, funRaw_el f⟩

/-- **Application.** -/
def gApp : (ℓ' : Nat) → {ℓ'' : Nat} → (e : ℓ'' = TypeTheory.imax ℓ ℓ') → {A : GU X p ℓ} →
    {B : KripkeFamily (glueCore X) A ℓ'} → GEl (gPi ℓ' e A B).code → KripkeFunction (glueCore X) A B
  | 0, _, _, A, B, F => gAppProp B ((piProp A B).holds_of_el (X := X) F)
  | _ + 1, _, _, _, B, F => funOf (B := B) F.val F.el

/-- The raw element of an abstraction into a positive level. -/
theorem gLam_val_succ {ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ (ℓ' + 1)) {A : GU X p ℓ}
    {B : KripkeFamily (glueCore X) A (ℓ' + 1)} (f : KripkeFunction (glueCore X) A B) :
    (gLam (ℓ' + 1) e f).val = funRaw f :=
  rfl

/-- The application of an element of a product into a positive level. -/
theorem gApp_succ {ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ (ℓ' + 1)) {A : GU X p ℓ}
    {B : KripkeFamily (glueCore X) A (ℓ' + 1)} (F : GEl (gPi (ℓ' + 1) e A B).code) :
    gApp (ℓ' + 1) e F = funOf (B := B) F.val F.el :=
  rfl

end Ops

/-! ## The laws into a positive level -/

section Pos

variable {p : K.P} {ℓ ℓ' : Nat}

/-- Two related elements of two codes at a later stage have related casts back. -/
theorem raw_rel_of_related {q s : K.P} {hs : K.le s p} {hs' : K.le s q} {A : GU X p ℓ} {A₁ : GU X q ℓ}
    (y : GEl (A.code.res hs)) (y₁ : GEl (A₁.code.res hs'))
    (r : Related (glueSetoid X s) (A := A.res hs) (B := A₁.res hs') y y₁) :
    Cd.rel A.code.top.code A₁.code.top.code s hs hs' y.raw y₁.raw :=
  (y.raw_hrel.symm.trans (((related_iff (A := A.res hs) (B := A₁.res hs') y y₁).1 r).trans y₁.raw_hrel)).2

/-- The product into a positive level along an arrow. -/
theorem piSec_along {q : K.P} (h : K.le q p) {A : GU X p ℓ} {A₁ : GU X q ℓ} {B : KripkeFamily (glueCore X) A ℓ'}
    {B₁ : KripkeFamily (glueCore X) A₁ ℓ'} (E : Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q))
    (H : FamilyAlong (glueCore X) h B B₁) :
    Cd.eq (piSec A B).top.code (piSec A₁ B₁).top.code q h (K.refl q) :=
  Cd.pi_congr X.am (piCd_ok B) (piCd_ok B₁) E (fam_along E H)

/-- Related elements of two products whose codes are equal, at a later stage, have related values at related
arguments, when the codes of the families at the arguments are equal. -/
theorem funOf_related {q s : K.P} {hs : K.le s p} {hs' : K.le s q} {A : GU X p ℓ} {A₁ : GU X q ℓ}
    {B : KripkeFamily (glueCore X) A ℓ'} {B₁ : KripkeFamily (glueCore X) A₁ ℓ'} (F : GEl (piSec A B))
    (F₁ : GEl (piSec A₁ B₁))
    (R : HRel (piSec A B).top (piSec A₁ B₁).top s hs hs' (rs F.val hs) (rs F₁.val hs'))
    (y : GEl (A.code.res hs)) (y₁ : GEl (A₁.code.res hs'))
    (r : Related (glueSetoid X s) (A := A.res hs) (B := A₁.res hs') y y₁) :
    Related (glueSetoid X s) (A := B.fam hs y) (B := B₁.fam hs' y₁) ((funOf (B := B) F.val F.el).f hs y)
      ((funOf (B := B₁) F₁.val F₁.el).f hs' y₁) := by
  have rr := raw_rel_of_related y y₁ r
  have o := piCd_ok B
  have o' := piCd_ok B₁
  have eb : Cd.eq (famU B s hs y.raw y.raw_el).code (famU B₁ s hs' y₁.raw y₁.raw_el).code s (K.refl s) (K.refl s) :=
    Cd.eqB_strict (h := hs) (h' := hs') o.2.1 o.2.2.2 o'.2.1 o'.2.2.2 R.1 (K.refl s) y.raw y₁.raw y.raw_el
      y₁.raw_el rr
  have m : Cd.rel (famU B s hs y.raw y.raw_el).code (famU B₁ s hs' y₁.raw y₁.raw_el).code s (K.refl s) (K.refl s)
      (F.val s hs y.raw y.raw_el) (F₁.val s hs' y₁.raw y₁.raw_el) :=
    Cd.pi_rel_app (h := hs) (h' := hs') o o' R.1 (Cd.el_mono _ F.el s hs) (Cd.el_mono _ F₁.el s hs') R.2 y.raw
      y.raw_el y₁.raw y₁.raw_el rr
  exact (related_iff (A := B.fam hs y) (B := B₁.fam hs' y₁) _ _).2
    ((funOf_hrel (B := B) F.val F.el hs y).symm.trans
      (HRel.trans ⟨eb, m⟩ (funOf_hrel (B := B₁) F₁.val F₁.el hs' y₁)))

/-- `β` into a positive level. -/
theorem funOf_funRaw {A : GU X p ℓ} {B : KripkeFamily (glueCore X) A ℓ'} (f : KripkeFunction (glueCore X) A B)
    {q : K.P} (h : K.le q p) (y : GEl (A.code.res h)) :
    (glueSetoid X q).Eqv (B.fam h y) ((funOf (funRaw f) (funRaw_el f)).f h y) (f.f h y) :=
  ((funOf_hrel (funRaw f) (funRaw_el f) h y).symm.trans
    (fun_hrel f h h (K.refl q) (GEl.ofRaw A.code h y.raw y.raw_el) y (GEl.ofRaw_raw A.code y))).2

/-- Extensionality into a positive level. -/
theorem piSec_ext {A : GU X p ℓ} {B : KripkeFamily (glueCore X) A ℓ'} (F G : GEl (piSec A B))
    (H : ∀ {q : K.P} (h : K.le q p) (y : GEl (A.code.res h)),
      (glueSetoid X q).Eqv (B.fam h y) ((funOf (B := B) F.val F.el).f h y) ((funOf (B := B) G.val G.el).f h y)) :
    Cd.rel (piSec A B).top.code (piSec A B).top.code p (K.refl p) (K.refl p) F.val G.val := by
  refine Cd.pi_rel_intro (h := K.refl p) (h' := K.refl p) (piCd_ok B) (piCd_ok B)
    (Cd.ok_refl _ (piCd_ok B) _ _) F.el G.el ?_
  intro s k x x' d d' r
  have r0 : Cd.rel A.code.top.code A.code.top.code s k k x (GEl.ofRaw A.code k x d).raw :=
    Cd.rel_symm _ _ (GEl.raw_ofRaw A.code k d)
  have r1 : Cd.rel A.code.top.code A.code.top.code s k k (GEl.ofRaw A.code k x d).raw x' :=
    (HRel.trans (a := A.code.top) (b := A.code.top) (c := A.code.top)
      ⟨Cd.ok_refl _ A.code.top.ok _ _, GEl.raw_ofRaw A.code k d⟩ ⟨Cd.ok_refl _ A.code.top.ok _ _, r⟩).2
  have h1 : HRel (famU B s k x d) (famU B s k _ (GEl.ofRaw A.code k x d).raw_el) s (K.refl s) (K.refl s)
      (F.val s k x d) (F.val s k _ (GEl.ofRaw A.code k x d).raw_el) :=
    ⟨fam_coh B s k x d s (K.refl s) _ (GEl.ofRaw A.code k x d).raw_el r0,
      (F.el s k).2 s (K.refl s) x _ d (GEl.ofRaw A.code k x d).raw_el r0⟩
  have h2 := funOf_hrel (B := B) F.val F.el k (GEl.ofRaw A.code k x d)
  have h3 := (eqv_iff (A := B.fam k (GEl.ofRaw A.code k x d)) _ _).1 (H k (GEl.ofRaw A.code k x d))
  have h4 := (funOf_hrel (B := B) G.val G.el k (GEl.ofRaw A.code k x d)).symm
  have h5 : HRel (famU B s k _ (GEl.ofRaw A.code k x d).raw_el) (famU B s k x' d') s (K.refl s) (K.refl s)
      (G.val s k _ (GEl.ofRaw A.code k x d).raw_el) (G.val s k x' d') :=
    ⟨fam_coh B s k _ (GEl.ofRaw A.code k x d).raw_el s (K.refl s) x' d' r1,
      (G.el s k).2 s (K.refl s) _ x' (GEl.ofRaw A.code k x d).raw_el d' r1⟩
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).2

end Pos

/-! ## The clauses of the class -/

section Laws

variable {p : K.P} {ℓ : Nat}

/-- The product along an arrow of stages. -/
theorem gPi_along {q : K.P} (h : K.le q p) : (ℓ' : Nat) → {ℓ'' : Nat} → (e : ℓ'' = TypeTheory.imax ℓ ℓ') →
    {A : GU X p ℓ} → {A₁ : GU X q ℓ} → {B : KripkeFamily (glueCore X) A ℓ'} →
    {B₁ : KripkeFamily (glueCore X) A₁ ℓ'} → CodeAlong (glueCore X) h A A₁ → FamilyAlong (glueCore X) h B B₁ →
    CodeAlong (glueCore X) h (gPi ℓ' e A B) (gPi ℓ' e A₁ B₁)
  | 0, _, e, A, A₁, B, B₁, c, H => by
    have E := (codeAlong_iff h A A₁).1 c
    refine (codeAlong_iff h (gPi 0 e A B) (gPi 0 e A₁ B₁)).2 ?_
    show Loc q (fun s k => (piProp A B).P s (K.trans k h) ↔ (piProp A₁ B₁).P s k)
    refine Loc.unit fun s k => ⟨fun P t kt y₁ => ?_, fun P t kt y => ?_⟩
    · exact (GU.holds_iff_of_eq _ _ t (K.refl t) (K.refl t)
        (H (K.trans kt k) (GEl.back E (K.trans kt k) y₁) y₁
          ((related_iff (A := A.res (K.trans (K.trans kt k) h)) (B := A₁.res (K.trans kt k)) _ _).2
            (GEl.back_hrel E (K.trans kt k) y₁)))).1 (P t kt (GEl.back E (K.trans kt k) y₁))
    · exact (GU.holds_iff_of_eq _ _ t (K.refl t) (K.refl t)
        (H (K.trans kt k) y (GEl.along E (K.trans kt k) y)
          ((related_iff (A := A.res (K.trans (K.trans kt k) h)) (B := A₁.res (K.trans kt k)) _ _).2
            (GEl.along_hrel E (K.trans kt k) y)))).2 (P t kt (GEl.along E (K.trans kt k) y))
  | ℓ' + 1, _, e, A, A₁, B, B₁, c, H =>
    (codeAlong_iff h (gPi (ℓ' + 1) e A B) (gPi (ℓ' + 1) e A₁ B₁)).2
      (piSec_along h ((codeAlong_iff h A A₁).1 c) H)

/-- Application along an arrow of stages. -/
theorem gApp_along {q : K.P} (h : K.le q p) : (ℓ' : Nat) → {ℓ'' : Nat} → (e : ℓ'' = TypeTheory.imax ℓ ℓ') →
    {A : GU X p ℓ} → {A₁ : GU X q ℓ} → {B : KripkeFamily (glueCore X) A ℓ'} →
    {B₁ : KripkeFamily (glueCore X) A₁ ℓ'} → CodeAlong (glueCore X) h A A₁ → FamilyAlong (glueCore X) h B B₁ →
    ∀ (F : GEl (gPi ℓ' e A B).code) (F₁ : GEl (gPi ℓ' e A₁ B₁).code),
      ElAlong (glueCore X) h (A := gPi ℓ' e A B) (A₁ := gPi ℓ' e A₁ B₁) F F₁ →
      FunctionAlong (glueCore X) h (gApp ℓ' e F) (gApp ℓ' e F₁)
  | 0, _, _, _, _, B, B₁, _, H, _, _, _ => fun h' y y₁ r =>
    gRelated_of_prop (A := B.fam (K.trans h' h) y) (B := B₁.fam h' y₁) (H h' y y₁ r) _ _
  | ℓ' + 1, _, e, A, A₁, B, B₁, _, _, F, F₁, R => fun h' y y₁ r =>
    funOf_related (hs := K.trans h' h) (hs' := h') (B := B) (B₁ := B₁) F F₁
      (((elAlong_iff h (A := gPi (ℓ' + 1) e A B) (A₁ := gPi (ℓ' + 1) e A₁ B₁) F F₁).1 R).mono _ h') y y₁ r

/-- Related functions over equal domains have related values. -/
theorem gApp_related : (ℓ' : Nat) → {ℓ'' : Nat} → (e : ℓ'' = TypeTheory.imax ℓ ℓ') →
    {A A₁ : GU X p ℓ} → {B : KripkeFamily (glueCore X) A ℓ'} → {B₁ : KripkeFamily (glueCore X) A₁ ℓ'} →
    (F : GEl (gPi ℓ' e A B).code) → (F₁ : GEl (gPi ℓ' e A₁ B₁).code) → (glueSetoid X p).CodeEq A A₁ →
    Related (glueSetoid X p) (A := gPi ℓ' e A B) (B := gPi ℓ' e A₁ B₁) F F₁ →
    ∀ {q : K.P} (h : K.le q p) (y : GEl (A.code.res h)) (y₁ : GEl (A₁.code.res h)),
      Related (glueSetoid X q) (A := A.res h) (B := A₁.res h) y y₁ →
      Related (glueSetoid X q) (A := B.fam h y) (B := B₁.fam h y₁) ((gApp ℓ' e F).f h y) ((gApp ℓ' e F₁).f h y₁)
  | 0, _, e, _, _, B, B₁, F, F₁, _, _ => fun h y y₁ _ =>
    gRelated_of_prop (A := B.fam h y) (B := B₁.fam h y₁)
      (GU.codeEq_of_holds _ _ (GU.holds_of_el _ ((gApp 0 e F).f h y)) (GU.holds_of_el _ ((gApp 0 e F₁).f h y₁)))
      _ _
  | ℓ' + 1, _, e, A, A₁, B, B₁, F, F₁, _, R => fun h y y₁ r =>
    funOf_related (hs := h) (hs' := h) (B := B) (B₁ := B₁) F F₁
      (((related_iff (A := gPi (ℓ' + 1) e A B) (B := gPi (ℓ' + 1) e A₁ B₁) F F₁).1 R).mono _ h) y y₁ r

/-- `β`. -/
theorem gBeta : (ℓ' : Nat) → {ℓ'' : Nat} → (e : ℓ'' = TypeTheory.imax ℓ ℓ') → {A : GU X p ℓ} →
    {B : KripkeFamily (glueCore X) A ℓ'} → (f : KripkeFunction (glueCore X) A B) → ∀ {q : K.P} (h : K.le q p)
    (y : GEl (A.code.res h)), (glueSetoid X q).Eqv (B.fam h y) ((gApp ℓ' e (gLam ℓ' e f)).f h y) (f.f h y)
  | 0, _, _, _, _, _ => fun _ _ => (glueCore X).prop_irrel _ _
  | _ + 1, _, _, _, _, f => fun h y => funOf_funRaw f h y

/-- Extensionality of functions. -/
theorem gExt : (ℓ' : Nat) → {ℓ'' : Nat} → (e : ℓ'' = TypeTheory.imax ℓ ℓ') → {A : GU X p ℓ} →
    {B : KripkeFamily (glueCore X) A ℓ'} → (F G : GEl (gPi ℓ' e A B).code) →
    (∀ {q : K.P} (h : K.le q p) (y : GEl (A.code.res h)),
      (glueSetoid X q).Eqv (B.fam h y) ((gApp ℓ' e F).f h y) ((gApp ℓ' e G).f h y)) →
    (glueSetoid X p).Eqv (gPi ℓ' e A B) F G
  | 0, _, _, _, _, F, G, _ => Loc.unit fun s k => ⟨F.el s k, G.el s k⟩
  | _ + 1, _, _, _, _, F, G, H => piSec_ext F G H

end Laws

/-! ## The structure -/

/-- **Dependent products of the sheaf model.** -/
def glueFullPi (X : Glue.Level.{v, u} K) : FullPi (glueCore X) where
  pi := fun {_ _ ℓ' _} e A B => gPi ℓ' e A B
  lam := fun {_ _ ℓ' _} e {_ _} f => gLam ℓ' e f
  app := fun {_ _ ℓ' _} e {_ _} F => gApp ℓ' e F
  pi_along := fun {_ _} h {_ ℓ' _} e {_ _ _ _} c H => gPi_along h ℓ' e c H
  app_along := fun {_ _} h {_ ℓ' _} e {_ _ _ _} c H F F₁ R => gApp_along h ℓ' e c H F F₁ R
  app_related := fun {_ _ ℓ' _} e {_ _ _ _} F F₁ c R {_} h y y₁ r => gApp_related ℓ' e F F₁ c R h y y₁ r
  beta := fun {_ _ ℓ' _} e {_ _} f {_} h y => gBeta ℓ' e f h y
  ext := fun {_ _ ℓ' _} e {_ _} F G H => gExt ℓ' e F G H

end SheafModel
