/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueLevel
import Sheaf.Glue.SigmaOps

/-!
# Binary sums of the sheaf model

The sum of two codes `A`, `B` of the sheaf model is the section of the derived sums `Cd.sumc` of the universe of
sheaves with gluing: the dependent sum over the constant sheaf of the booleans of the family that is `A` at `true`
and `B` at `false`. The base family of the level of the model has the booleans as its first summand.

* `sumFam A B`, `sumU A B`: the family of codes over the booleans and the sum of the universe; `sumSec A B`: the
  section; `gSum`: the code of the model.
* `gInl`, `gInr`: the injections, Kripke functions into the constant family of the sum. The value at an element of
  the member of `A` at a later stage is the injection of the universe into the sum at the stage of `A`, cast to the
  member of the section (`gInlEl`, `gInrEl`).
* `gSumRec`: the case analysis with a dependent motive `M`. The universe has the case analysis into one code only
  (`Cd.sumCase`), so the eliminator goes through the sum `Σ z, M z` of the universe over the family of codes of the
  motive: the branches are `a ↦ (inl a, l a)` and `b ↦ (inr b, r b)` (`recCases`), the first component of the result
  is related to the argument (`recRaw_fst`, on the cover where the argument is an injection), and the value is the
  cast of the second component along the motive. No case distinction on the level of the motive is needed: a code of
  level `0` is a code of the universe like the others.
* `gSumRec_hrel`: the values of the eliminator at two stages, at elements related below, are related;
  `gSumRec_inl`, `gSumRec_inr`: the computation rules; `gSumRec_along`: naturality, proved on the cover where the
  argument is an injection (`gSum_locally`) from the computation rules.
* `glueFullSum K : FullSum (modelCore K)`.

The first section has lemmas on the universe of sheaves: relations between raw elements of codes at two stages.
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue

variable {K : BasePreorder.{v}} [Topology K]

/-! ## Relations between raw elements at two stages

`CRel`, `tr_crel`, `inj_rel2` concern the sums of the universe, `spair_rel_res` its dependent sums, and `sec_hrel`,
`sec_hrel2` the sections of codes. -/

section TwoStages

section Raw

variable {Bs : Base.{v, u} K}

/-- Two raw elements of two codes are related at a stage below both, and the codes are equal there (`HRel` for codes
that are not packed with the proof that they are codes of the universe). -/
def CRel {p p' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
    (a : Cd Bs p L) (b : Cd Bs p' L') (q : K.P) (h : K.le q p) (h' : K.le q p') (x : Sec.{v, u} L q h)
    (y : Sec.{v, u} L' q h') : Prop :=
  Cd.eq a b q h h' ∧ Cd.rel a b q h h' x y

variable {p p' p'' : K.P} {L : ∀ q, K.le q p → Type (max v u)} {L' : ∀ q, K.le q p' → Type (max v u)}
  {L'' : ∀ q, K.le q p'' → Type (max v u)} {a : Cd Bs p L} {b : Cd Bs p' L'} {c : Cd Bs p'' L''} {q : K.P}
  {h : K.le q p} {h' : K.le q p'} {h'' : K.le q p''} {x : Sec.{v, u} L q h} {y : Sec.{v, u} L' q h'}
  {z : Sec.{v, u} L'' q h''}

theorem CRel.symm (r : CRel a b q h h' x y) : CRel b a q h' h y x :=
  ⟨Cd.eq_symm _ _ r.1, Cd.rel_symm _ _ r.2⟩

theorem CRel.trans (r : CRel a b q h h' x y) (r' : CRel b c q h' h'' y z) : CRel a c q h h'' x z :=
  ⟨Cd.eq_trans _ _ _ r.1 r'.1, Cd.rel_trans _ _ _ r.1 r'.1 r.2 r'.2⟩

theorem CRel.mono (r : CRel a b q h h' x y) (s : K.P) (k : K.le s q) :
    CRel a b s (K.trans k h) (K.trans k h') (rs x k) (rs y k) :=
  ⟨Cd.eq_mono _ _ q h h' r.1 s k, Cd.rel_mono _ _ q h h' x y r.2 s k⟩

end Raw

section Inj

variable {ι : Type (max v u)} {X : ι → Type (max v u)} {Bs₀ : Base.{v, u} K} [Base.Strict Bs₀] {i : ι}
  {p p' : K.P} {F : CFam.{v, u} X Bs₀ i p} {F' : CFam.{v, u} X Bs₀ i p'} (S : Base.Amalg (CBase.{v, u} X Bs₀))
  (g : F.Good) (g' : F'.Good) (a : X i) {q : K.P} {h : K.le q p} {y : Sec.{v, u} (F.L a q h) q (K.refl q)}
  (hy : Cd.el (F.cd a q h) q (K.refl q) y) {q' : K.P} {h' : K.le q' p'}
  {y' : Sec.{v, u} (F'.L a q' h') q' (K.refl q')} (hy' : Cd.el (F'.cd a q' h') q' (K.refl q') y')

/-- The transports of two elements of the codes of one value in two families, to a stage and to a later stage, are
related when the elements are related at the later stage. -/
theorem tr_crel {s t : K.P} (k : K.le s q) (k' : K.le t q') (kt : K.le t s)
    (R : CRel (F.cd a q h) (F'.cd a q' h') t (K.trans kt k) k' (rs y (K.trans kt k)) (rs y' k')) :
    CRel (F.cd a s (K.trans k h)) (F'.cd a t (K.trans k' h')) t kt (K.refl t)
      (rs (F.tr S g a h y hy s k) kt) (F'.tr S g' a h' y' hy' t k') :=
  ((CRel.mono ⟨g.coh a q h s k, CFam.tr_rel S g hy s k⟩ t kt).symm.trans R).trans
    ⟨g'.coh a q' h' t k', CFam.tr_rel S g' hy' t k'⟩

/-- **The injections of one value into the sums of two families, at two stages, are related below both stages when
the elements are.** For one family this is the naturality of the injection, for two families its congruence. -/
theorem inj_rel2 {w : K.P} (kw : K.le w q) (kw' : K.le w q')
    (R : CRel (F.cd a q h) (F'.cd a q' h') w kw kw' (rs y kw) (rs y' kw')) :
    Cd.rel (Cd.coprod F) (Cd.coprod F') w (K.trans kw h) (K.trans kw' h') (rs (Cd.inj S g a h y hy) kw)
      (rs (Cd.inj S g' a h' y' hy') kw') :=
  Loc.unit fun _ k t kt =>
    ⟨⟨(Base.const_r_constEl.{v, u} a a t (K.trans (K.trans (K.trans kt k) kw) h)
          (K.trans (K.trans (K.trans kt k) kw') h')).2 (Loc.unit fun _ _ => rfl),
        (tr_crel S g g' a hy hy' (K.trans k kw) (K.trans (K.trans kt k) kw') kt (R.mono t (K.trans kt k))).2⟩,
      ⟨(Base.const_r_constEl.{v, u} a a t (K.trans (K.trans (K.trans kt k) kw) h)
          (K.trans (K.trans (K.trans kt k) kw') h')).2 (Loc.unit fun _ _ => rfl),
        Cd.rel_symm _ _ (tr_crel S g' g a hy' hy (K.trans k kw') (K.trans (K.trans kt k) kw) kt
          ((R.mono t (K.trans kt k)).symm)).2⟩⟩

end Inj

section Pair

variable {Bs : Base.{v, u} K} [Base.Strict Bs] {p : K.P} {L : ∀ q, K.le q p → Type (max v u)}
  {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {M : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h), D q h x → ∀ s, K.le s q → Type (max v u)}
  {a : Cd Bs p L} {b : ∀ q (h : K.le q p) (x : Sec.{v, u} L q h) (d : D q h x), Cd Bs q (M q h x d)}
  (S : Base.Amalg Bs) (o : Cd.Ok (.sigma D a b))

/-- **Two pairs at two stages are related below both stages when their components are.** -/
theorem spair_rel_res {t : K.P} {k : K.le t p} (x : Sec.{v, u} L t k) (hx : Cd.el a t k x)
    (y : Sec.{v, u} (M t k x (Cd.sdom o hx)) t (K.refl t)) (hy : Cd.el (b t k x (Cd.sdom o hx)) t (K.refl t) y)
    {t' : K.P} {k' : K.le t' p} (x' : Sec.{v, u} L t' k') (hx' : Cd.el a t' k' x')
    (y' : Sec.{v, u} (M t' k' x' (Cd.sdom o hx')) t' (K.refl t'))
    (hy' : Cd.el (b t' k' x' (Cd.sdom o hx')) t' (K.refl t') y') {w : K.P} (kw : K.le w t) (kw' : K.le w t')
    (r : Cd.rel a a w (K.trans kw k) (K.trans kw' k') (rs x kw) (rs x' kw'))
    (R : Cd.rel (b t k x (Cd.sdom o hx)) (b t' k' x' (Cd.sdom o hx')) w kw kw' (rs y kw) (rs y' kw')) :
    Cd.rel (.sigma D a b) (.sigma D a b) w (K.trans kw k) (K.trans kw' k') (rs (Cd.spair S o x hx y hy) kw)
      (rs (Cd.spair S o x' hx' y' hy') kw') :=
  Cd.srel_intro o (Cd.el_mono _ (Cd.spair_el S o x hx y hy) w kw) (Cd.el_mono _ (Cd.spair_el S o x' hx' y' hy') w kw')
    r
    (Cd.coh_trans o.2.1 o.2.2.2 (Cd.rel_symm _ _ (Cd.spair_snd S o x hx y hy w kw))
      (Cd.coh_trans o.2.1 o.2.2.2 R (Cd.spair_snd S o x' hx' y' hy' w kw') r
        (Cd.el_rel a (Cd.el_mono a hx' w kw')))
      (Cd.el_rel a (Cd.el_mono a hx w kw)) r)

end Pair

section Sec

variable {X : Glue.Level.{v, u} K} {p : K.P} {ℓ ℓ' : Nat} {A : GU X p ℓ}
  {T : ∀ {q : K.P} (h : K.le q p), GEl (A.code.res h) → GU X q ℓ'}

/-- **The values of a section at two stages, at elements that are related below, are related** (`fun_hrel` for a
`KripkeSection`). -/
theorem sec_hrel (l : KripkeSection (glueCore X) A T) {s t : K.P} (hs : K.le s p) (ht : K.le t p)
    (kt : K.le t s) (y : GEl (A.code.res hs)) (y' : GEl (A.code.res ht))
    (r : HRel (A.code.res hs).top (A.code.res ht).top t kt (K.refl t) (rs y.val kt) y'.val) :
    HRel (T hs y).code.top (T ht y').code.top t kt (K.refl t) (rs (l.f hs y).val kt) (l.f ht y').val :=
  (gResEl_hrel kt (l.f hs y)).trans ((related_iff (A := (T hs y).res kt) (B := T ht y') _ _).1
    (l.coh hs kt y y' ((related_iff (A := (A.res hs).res kt) (B := A.res ht) _ _).2
      ((gResEl_hrel kt y).symm.trans r))))

/-- The values of a section at two stages, at elements whose restrictions to a stage below both are related, are
related there. -/
theorem sec_hrel2 (l : KripkeSection (glueCore X) A T) {s s' t : K.P} (hs : K.le s p) (hs' : K.le s' p)
    (kt : K.le t s) (kt' : K.le t s') (y : GEl (A.code.res hs)) (y' : GEl (A.code.res hs'))
    (r : HRel (A.code.res hs).top (A.code.res hs').top t kt kt' (rs y.val kt) (rs y'.val kt')) :
    HRel (T hs y).code.top (T hs' y').code.top t kt kt' (rs (l.f hs y).val kt) (rs (l.f hs' y').val kt') :=
  (sec_hrel l hs (K.trans kt hs) kt y (gResEl kt y) (gResEl_hrel kt y)).trans
    (sec_hrel l hs' (K.trans kt hs) kt' y' (gResEl kt y) (r.symm.trans (gResEl_hrel kt y))).symm

end Sec

end TwoStages

variable [XE : ExtraBase.{v, u} K]

/-! ## The code -/

section Code

variable {p : K.P}

/-- The family of the two sections of codes over the booleans: `A` at `true`, `B` at `false`. -/
abbrev sumFam (A B : GCode (modelLevelE.{v, u} K) p) :
    CFam.{v, u} Cd.XB.{max v u} (modelBase₀.{v, u} K) PUnit.unit p :=
  CFam.two (fun q h => (A.sec q h).code) (fun q h => (B.sec q h).code)

theorem sumFam_good (A B : GCode (modelLevelE.{v, u} K) p) : (sumFam A B).Good :=
  CFam.two_good (fun q h => (A.sec q h).ok) (fun q h s k => A.coh q h s k) (fun q h => (B.sec q h).ok)
    (fun q h s k => B.coh q h s k)

/-- The sum of two sections of codes, as a code of the universe at the stage of the sections. -/
def sumU (A B : GCode (modelLevelE.{v, u} K) p) : UCode (modelLevelE.{v, u} K).Bs p :=
  ⟨_, Cd.coprod (sumFam A B), Cd.coprod_ok (sumFam_good A B)⟩

/-- The sums of two pairs of sections whose members are equal below a stage are equal at that stage. -/
theorem sumU_eq {p' : K.P} {A B : GCode (modelLevelE.{v, u} K) p} {A₁ B₁ : GCode (modelLevelE.{v, u} K) p'}
    {q : K.P} (h : K.le q p) (h' : K.le q p')
    (EA : ∀ w (k : K.le w p) (k' : K.le w p'), K.le w q →
      Cd.eq (A.sec w k).code (A₁.sec w k').code w (K.refl w) (K.refl w))
    (EB : ∀ w (k : K.le w p) (k' : K.le w p'), K.le w q →
      Cd.eq (B.sec w k).code (B₁.sec w k').code w (K.refl w) (K.refl w)) :
    Cd.eq (sumU A B).code (sumU A₁ B₁).code q h h' :=
  Cd.sumc_congr (modelLevelE.{v, u} K).am (sumFam_good A B) (sumFam_good A₁ B₁) EA EB

/-- The members of two sections that are equal along an arrow are equal. -/
theorem link_of_eq {q : K.P} {h : K.le q p} {A : GCode (modelLevelE.{v, u} K) p}
    {A₁ : GCode (modelLevelE.{v, u} K) q} (E : Cd.eq A.top.code A₁.top.code q h (K.refl q)) :
    ∀ w (k : K.le w p) (k' : K.le w q), K.le w q →
      Cd.eq (A.sec w k).code (A₁.sec w k').code w (K.refl w) (K.refl w) :=
  fun w k k' _ => Cd.eq_trans _ _ _ (Cd.eq_symm _ _ (A.coh_top k))
    (Cd.eq_trans _ _ _ (Cd.eq_mono _ _ q h _ E w k') (A₁.coh_top k'))

/-- The sums of two pairs of sections that are equal along an arrow are equal along it. -/
theorem sumU_along {q : K.P} {h : K.le q p} {A B : GCode (modelLevelE.{v, u} K) p}
    {A₁ B₁ : GCode (modelLevelE.{v, u} K) q} (EA : Cd.eq A.top.code A₁.top.code q h (K.refl q))
    (EB : Cd.eq B.top.code B₁.top.code q h (K.refl q)) :
    Cd.eq (sumU A B).code (sumU A₁ B₁).code q h (K.refl q) :=
  sumU_eq h (K.refl q) (link_of_eq EA) (link_of_eq EB)

/-- **The section of the sums**: at a later stage, the sum of the restricted sections. -/
def sumSec (A B : GCode (modelLevelE.{v, u} K) p) : GCode (modelLevelE.{v, u} K) p where
  sec := fun _ k => sumU (A.res k) (B.res k)
  coh := fun _ k t kt => sumU_eq (A := A.res k) (B := B.res k) (A₁ := A.res (K.trans kt k))
    (B₁ := B.res (K.trans kt k)) kt (K.refl t) (fun w _ _ _ => Cd.ok_refl _ (A.sec w _).ok w (K.refl w))
    (fun w _ _ _ => Cd.ok_refl _ (B.sec w _).ok w (K.refl w))

/-- **The sum of the sheaf model**, a code of a positive level. -/
def gSum {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : GU (modelLevelE.{v, u} K) p ℓ) : GU (modelLevelE.{v, u} K) p ℓ :=
  GU.ofCode hℓ (sumSec A.code B.code)

/-- The code of the sum at the stage is the sum of the universe. -/
theorem gSum_top {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : GU (modelLevelE.{v, u} K) p ℓ) :
    (gSum hℓ A B).code.top = sumU A.code B.code :=
  rfl

end Code

/-! ## The injections -/

section Inj

variable {p : K.P}

/-- The first injection at a later stage: the injection of the universe into the sum at the stage of the sections,
cast to the member of the section of the sums. -/
def gInlEl (A B : GCode (modelLevelE.{v, u} K) p) {q : K.P} (h : K.le q p) (y : GEl (A.res h)) :
    GEl ((sumSec A B).res h) :=
  GEl.ofRaw (sumSec A B) h (Cd.inl (modelLevelE.{v, u} K).am (sumFam_good A B) h y.val y.el)
    (Cd.inl_el (modelLevelE.{v, u} K).am (sumFam_good A B) y.el)

/-- The second injection at a later stage. -/
def gInrEl (A B : GCode (modelLevelE.{v, u} K) p) {q : K.P} (h : K.le q p) (y : GEl (B.res h)) :
    GEl ((sumSec A B).res h) :=
  GEl.ofRaw (sumSec A B) h (Cd.inr (modelLevelE.{v, u} K).am (sumFam_good A B) h y.val y.el)
    (Cd.inr_el (modelLevelE.{v, u} K).am (sumFam_good A B) y.el)

/-- **The first injections into two equal sums, at two stages, of elements related below are related.** -/
theorem gInl_hrel {p' : K.P} (A B : GCode (modelLevelE.{v, u} K) p) (A₁ B₁ : GCode (modelLevelE.{v, u} K) p')
    {s t : K.P} (hs : K.le s p) (ht : K.le t p') (kt : K.le t s)
    (ES : Cd.eq (sumU A B).code (sumU A₁ B₁).code t (K.trans kt hs) ht) (y : GEl (A.res hs))
    (y' : GEl (A₁.res ht)) (r : HRel (A.res hs).top (A₁.res ht).top t kt (K.refl t) (rs y.val kt) y'.val) :
    HRel ((sumSec A B).res hs).top ((sumSec A₁ B₁).res ht).top t kt (K.refl t) (rs (gInlEl A B hs y).val kt)
      (gInlEl A₁ B₁ ht y').val := by
  have m : HRel (sumU A B) (sumU A₁ B₁) t (K.trans kt hs) ht
      (rs (Cd.inl (modelLevelE.{v, u} K).am (sumFam_good A B) hs y.val y.el) kt)
      (Cd.inl (modelLevelE.{v, u} K).am (sumFam_good A₁ B₁) ht y'.val y'.el) :=
    ⟨ES, inj_rel2 (modelLevelE.{v, u} K).am (sumFam_good A B) (sumFam_good A₁ B₁) (ULift.up true) y.el y'.el kt
      (K.refl t) r⟩
  exact (((GEl.ofRaw_hrel (sumSec A B) hs _ _).symm.mono t kt).trans m).trans
    (GEl.ofRaw_hrel (sumSec A₁ B₁) ht _ _)

/-- The second injections into two equal sums, at two stages, of elements related below are related. -/
theorem gInr_hrel {p' : K.P} (A B : GCode (modelLevelE.{v, u} K) p) (A₁ B₁ : GCode (modelLevelE.{v, u} K) p')
    {s t : K.P} (hs : K.le s p) (ht : K.le t p') (kt : K.le t s)
    (ES : Cd.eq (sumU A B).code (sumU A₁ B₁).code t (K.trans kt hs) ht) (y : GEl (B.res hs))
    (y' : GEl (B₁.res ht)) (r : HRel (B.res hs).top (B₁.res ht).top t kt (K.refl t) (rs y.val kt) y'.val) :
    HRel ((sumSec A B).res hs).top ((sumSec A₁ B₁).res ht).top t kt (K.refl t) (rs (gInrEl A B hs y).val kt)
      (gInrEl A₁ B₁ ht y').val := by
  have m : HRel (sumU A B) (sumU A₁ B₁) t (K.trans kt hs) ht
      (rs (Cd.inr (modelLevelE.{v, u} K).am (sumFam_good A B) hs y.val y.el) kt)
      (Cd.inr (modelLevelE.{v, u} K).am (sumFam_good A₁ B₁) ht y'.val y'.el) :=
    ⟨ES, inj_rel2 (modelLevelE.{v, u} K).am (sumFam_good A B) (sumFam_good A₁ B₁) (ULift.up false) y.el y'.el kt
      (K.refl t) r⟩
  exact (((GEl.ofRaw_hrel (sumSec A B) hs _ _).symm.mono t kt).trans m).trans
    (GEl.ofRaw_hrel (sumSec A₁ B₁) ht _ _)

variable {ℓ : Nat}

/-- **The first injection**, a Kripke function into the constant family of the sum. -/
def gInl (hℓ : 1 ≤ ℓ) (A B : GU (modelLevelE.{v, u} K) p ℓ) :
    KripkeFunction (modelCoreE.{v, u} K) A (constFamily (modelCoreE.{v, u} K) A (gSum hℓ A B)) where
  f := fun {_} h y => gInlEl A.code B.code h y
  resp := fun {q} h {y y'} r => (hEqv_iff _ _ _).2
    (gInl_hrel A.code B.code A.code B.code h h (K.refl q) (Cd.ok_refl _ (sumU A.code B.code).ok _ _) y y'
      ⟨Cd.ok_refl _ (A.code.res h).top.ok _ _, r⟩).2
  nat := fun {_ _} h h' y => (hEqv_iff _ _ _).2
    ((gResEl_hrel h' (gInlEl A.code B.code h y)).symm.trans
      (gInl_hrel A.code B.code A.code B.code h (K.trans h' h) h' (Cd.ok_refl _ (sumU A.code B.code).ok _ _) y
        (resR (modelCoreE.{v, u} K) h h' y)
        ((gResEl_hrel h' y).trans (HRel.coe (modelLevelE.{v, u} K).am _ (gResEl h' y).el)))).2

/-- **The second injection**, a Kripke function into the constant family of the sum. -/
def gInr (hℓ : 1 ≤ ℓ) (A B : GU (modelLevelE.{v, u} K) p ℓ) :
    KripkeFunction (modelCoreE.{v, u} K) B (constFamily (modelCoreE.{v, u} K) B (gSum hℓ A B)) where
  f := fun {_} h y => gInrEl A.code B.code h y
  resp := fun {q} h {y y'} r => (hEqv_iff _ _ _).2
    (gInr_hrel A.code B.code A.code B.code h h (K.refl q) (Cd.ok_refl _ (sumU A.code B.code).ok _ _) y y'
      ⟨Cd.ok_refl _ (B.code.res h).top.ok _ _, r⟩).2
  nat := fun {_ _} h h' y => (hEqv_iff _ _ _).2
    ((gResEl_hrel h' (gInrEl A.code B.code h y)).symm.trans
      (gInr_hrel A.code B.code A.code B.code h (K.trans h' h) h' (Cd.ok_refl _ (sumU A.code B.code).ok _ _) y
        (resR (modelCoreE.{v, u} K) h h' y)
        ((gResEl_hrel h' y).trans (HRel.coe (modelLevelE.{v, u} K).am _ (gResEl h' y).el)))).2

/-- The sums of codes that are restrictions of each other are restrictions of each other. -/
theorem gSum_along {q : K.P} (h : K.le q p) (hℓ : 1 ≤ ℓ) {A B : GU (modelLevelE.{v, u} K) p ℓ}
    {A₁ B₁ : GU (modelLevelE.{v, u} K) q ℓ} (cA : CodeAlong (modelCoreE.{v, u} K) h A A₁)
    (cB : CodeAlong (modelCoreE.{v, u} K) h B B₁) :
    CodeAlong (modelCoreE.{v, u} K) h (gSum hℓ A B) (gSum hℓ A₁ B₁) :=
  (codeAlong_iff h (gSum hℓ A B) (gSum hℓ A₁ B₁)).2
    (sumU_along ((codeAlong_iff h A A₁).1 cA) ((codeAlong_iff h B B₁).1 cB))

theorem gInl_along {q : K.P} (h : K.le q p) (hℓ : 1 ≤ ℓ) {A B : GU (modelLevelE.{v, u} K) p ℓ}
    {A₁ B₁ : GU (modelLevelE.{v, u} K) q ℓ} (cA : CodeAlong (modelCoreE.{v, u} K) h A A₁)
    (cB : CodeAlong (modelCoreE.{v, u} K) h B B₁) :
    FunctionAlong (modelCoreE.{v, u} K) h (gInl hℓ A B) (gInl hℓ A₁ B₁) :=
  fun {s} h' y y₁ r =>
    (related_iff (A := (gSum hℓ A B).res (K.trans h' h)) (B := (gSum hℓ A₁ B₁).res h') _ _).2
      (gInl_hrel A.code B.code A₁.code B₁.code (K.trans h' h) h' (K.refl s)
        (Cd.eq_mono _ _ q h (K.refl q)
          (sumU_along ((codeAlong_iff h A A₁).1 cA) ((codeAlong_iff h B B₁).1 cB)) s h') y y₁
        ((related_iff (A := A.res (K.trans h' h)) (B := A₁.res h') y y₁).1 r))

theorem gInr_along {q : K.P} (h : K.le q p) (hℓ : 1 ≤ ℓ) {A B : GU (modelLevelE.{v, u} K) p ℓ}
    {A₁ B₁ : GU (modelLevelE.{v, u} K) q ℓ} (cA : CodeAlong (modelCoreE.{v, u} K) h A A₁)
    (cB : CodeAlong (modelCoreE.{v, u} K) h B B₁) :
    FunctionAlong (modelCoreE.{v, u} K) h (gInr hℓ A B) (gInr hℓ A₁ B₁) :=
  fun {s} h' y y₁ r =>
    (related_iff (A := (gSum hℓ A B).res (K.trans h' h)) (B := (gSum hℓ A₁ B₁).res h') _ _).2
      (gInr_hrel A.code B.code A₁.code B₁.code (K.trans h' h) h' (K.refl s)
        (Cd.eq_mono _ _ q h (K.refl q)
          (sumU_along ((codeAlong_iff h A A₁).1 cA) ((codeAlong_iff h B B₁).1 cB)) s h') y y₁
        ((related_iff (A := B.res (K.trans h' h)) (B := B₁.res h') y y₁).1 r))

end Inj

/-! ## The case analysis -/

section Rec

variable {p : K.P} {ℓ ℓ' : Nat} {hℓ : 1 ≤ ℓ} {A B : GU (modelLevelE.{v, u} K) p ℓ}
  (M : KripkeFamily (modelCoreE.{v, u} K) (gSum hℓ A B) ℓ')
  (l : KripkeSection (modelCoreE.{v, u} K) A (fun h a => M.fam h ((gInl hℓ A B).f h a)))
  (r : KripkeSection (modelCoreE.{v, u} K) B (fun h b => M.fam h ((gInr hℓ A B).f h b)))

/-- The code of the sum `Σ z, M z` of the universe over the family of codes of the motive: the target of the case
analysis of the universe. -/
abbrev recCd : Cd (modelLevelE.{v, u} K).Bs p (Cd.SgL (gSum hℓ A B).Dom (fun q h x d => (famU M q h x d).L)) :=
  .sigma (gSum hℓ A B).Dom (gSum hℓ A B).code.top.code (fun q h x d => (famU M q h x d).code)

theorem recCd_ok : (recCd M).Ok := fam_ok M

/-- The first branch: `a ↦ (inl a, l a)`. The value of `l` at `a` is an element of the code of the family of codes
of the motive at the injection of the universe, without a cast. -/
def recL (q : K.P) (h : K.le q p) (y : Sec.{v, u} (A.code.sec q h).L q (K.refl q))
    (hy : Cd.el (A.code.sec q h).code q (K.refl q) y) :
    Sec.{v, u} (Cd.SgL (gSum hℓ A B).Dom (fun q h x d => (famU M q h x d).L)) q h :=
  Cd.spair (modelLevelE.{v, u} K).am (recCd_ok M)
    (Cd.inl (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) h y hy)
    (Cd.inl_el (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) hy) (l.f h ⟨y, hy⟩).val (l.f h ⟨y, hy⟩).el

/-- The second branch: `b ↦ (inr b, r b)`. -/
def recR (q : K.P) (h : K.le q p) (y : Sec.{v, u} (B.code.sec q h).L q (K.refl q))
    (hy : Cd.el (B.code.sec q h).code q (K.refl q) y) :
    Sec.{v, u} (Cd.SgL (gSum hℓ A B).Dom (fun q h x d => (famU M q h x d).L)) q h :=
  Cd.spair (modelLevelE.{v, u} K).am (recCd_ok M)
    (Cd.inr (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) h y hy)
    (Cd.inr_el (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) hy) (r.f h ⟨y, hy⟩).val (r.f h ⟨y, hy⟩).el

theorem recL_el (q : K.P) (h : K.le q p) (y : Sec.{v, u} (A.code.sec q h).L q (K.refl q))
    (hy : Cd.el (A.code.sec q h).code q (K.refl q) y) : Cd.el (recCd M) q h (recL M l q h y hy) :=
  Cd.spair_el (modelLevelE.{v, u} K).am (recCd_ok M) _ _ _ _

theorem recR_el (q : K.P) (h : K.le q p) (y : Sec.{v, u} (B.code.sec q h).L q (K.refl q))
    (hy : Cd.el (B.code.sec q h).code q (K.refl q) y) : Cd.el (recCd M) q h (recR M r q h y hy) :=
  Cd.spair_el (modelLevelE.{v, u} K).am (recCd_ok M) _ _ _ _

/-- The first branch respects the relation of elements across the stages. -/
theorem recL_rel (t : K.P) (k : K.le t p) (y : Sec.{v, u} (A.code.sec t k).L t (K.refl t))
    (hy : Cd.el (A.code.sec t k).code t (K.refl t) y) (t' : K.P) (k' : K.le t' p)
    (y' : Sec.{v, u} (A.code.sec t' k').L t' (K.refl t')) (hy' : Cd.el (A.code.sec t' k').code t' (K.refl t') y')
    (w : K.P) (kw : K.le w t) (kw' : K.le w t')
    (R : Cd.rel (A.code.sec t k).code (A.code.sec t' k').code w kw kw' (rs y kw) (rs y' kw')) :
    Cd.rel (recCd M) (recCd M) w (K.trans kw k) (K.trans kw' k') (rs (recL M l t k y hy) kw)
      (rs (recL M l t' k' y' hy') kw') :=
  spair_rel_res (modelLevelE.{v, u} K).am (recCd_ok M) _ _ _ _ _ _ _ _ kw kw'
    (inj_rel2 (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) (sumFam_good A.code B.code) (ULift.up true) hy
      hy' kw kw' ⟨A.code.coh2 k k' kw kw', R⟩)
    (sec_hrel2 l k k' kw kw' ⟨y, hy⟩ ⟨y', hy'⟩ ⟨A.code.coh2 k k' kw kw', R⟩).2

/-- The second branch respects the relation of elements across the stages. -/
theorem recR_rel (t : K.P) (k : K.le t p) (y : Sec.{v, u} (B.code.sec t k).L t (K.refl t))
    (hy : Cd.el (B.code.sec t k).code t (K.refl t) y) (t' : K.P) (k' : K.le t' p)
    (y' : Sec.{v, u} (B.code.sec t' k').L t' (K.refl t')) (hy' : Cd.el (B.code.sec t' k').code t' (K.refl t') y')
    (w : K.P) (kw : K.le w t) (kw' : K.le w t')
    (R : Cd.rel (B.code.sec t k).code (B.code.sec t' k').code w kw kw' (rs y kw) (rs y' kw')) :
    Cd.rel (recCd M) (recCd M) w (K.trans kw k) (K.trans kw' k') (rs (recR M r t k y hy) kw)
      (rs (recR M r t' k' y' hy') kw') :=
  spair_rel_res (modelLevelE.{v, u} K).am (recCd_ok M) _ _ _ _ _ _ _ _ kw kw'
    (inj_rel2 (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) (sumFam_good A.code B.code) (ULift.up false) hy
      hy' kw kw' ⟨B.code.coh2 k k' kw kw', R⟩)
    (sec_hrel2 r k k' kw kw' ⟨y, hy⟩ ⟨y', hy'⟩ ⟨B.code.coh2 k k' kw kw', R⟩).2

/-- The branches of the case analysis of the universe into `Σ z, M z`. -/
def recCases : Cd.CCases (sumFam A.code B.code) (recCd M) :=
  Cd.CCases.two (recL M l) (recL_el M l) (recL_rel M l) (recR M r) (recR_el M r) (recR_rel M r)

/-- The case analysis of the universe on a raw element of the sum at a later stage: an element of `Σ z, M z`. -/
def recRaw {q : K.P} (h : K.le q p) (z : Sec.{v, u} (sumU A.code B.code).L q h)
    (hz : Cd.el (sumU A.code B.code).code q h z) :
    Sec.{v, u} (Cd.SgL (gSum hℓ A B).Dom (fun q h x d => (famU M q h x d).L)) q h :=
  Cd.sumCase (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) (recCd_ok M) (recCases M l r) z hz

variable {q : K.P} (h : K.le q p)

theorem recRaw_el {z : Sec.{v, u} (sumU A.code B.code).L q h} (hz : Cd.el (sumU A.code B.code).code q h z) :
    Cd.el (recCd M) q h (recRaw M l r h z hz) :=
  Cd.sumCase_el (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) (recCd_ok M) (recCases M l r) hz

/-- The case analysis at a first injection is the first branch. -/
theorem recRaw_inl (y : Sec.{v, u} (A.code.sec q h).L q (K.refl q))
    (hy : Cd.el (A.code.sec q h).code q (K.refl q) y) :
    Cd.rel (recCd M) (recCd M) q h h
      (recRaw M l r h (Cd.inl (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) h y hy)
        (Cd.inl_el (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) hy)) (recL M l q h y hy) :=
  Cd.sumCase_inl (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) hy (recCd_ok M) (recCases M l r)

/-- The case analysis at a second injection is the second branch. -/
theorem recRaw_inr (y : Sec.{v, u} (B.code.sec q h).L q (K.refl q))
    (hy : Cd.el (B.code.sec q h).code q (K.refl q) y) :
    Cd.rel (recCd M) (recCd M) q h h
      (recRaw M l r h (Cd.inr (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) h y hy)
        (Cd.inr_el (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) hy)) (recR M r q h y hy) :=
  Cd.sumCase_inr (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) hy (recCd_ok M) (recCases M l r)

/-- The case analyses at two stages, at raw elements related below, are related. -/
theorem recRaw_rel2 {s t : K.P} (hs : K.le s p) (ht : K.le t p) (kt : K.le t s)
    {z : Sec.{v, u} (sumU A.code B.code).L s hs} (hz : Cd.el (sumU A.code B.code).code s hs z)
    {z' : Sec.{v, u} (sumU A.code B.code).L t ht} (hz' : Cd.el (sumU A.code B.code).code t ht z')
    (R : Cd.rel (sumU A.code B.code).code (sumU A.code B.code).code t ht ht (rs z kt) z') :
    Cd.rel (recCd M) (recCd M) t ht ht (rs (recRaw M l r hs z hz) kt) (recRaw M l r ht z' hz') :=
  Cd.rel_trans_self (recCd_ok M)
    (Cd.sumCase_res (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) (recCd_ok M) (recCases M l r) hz t kt)
    (Cd.sumCase_rel (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) (recCd_ok M) (recCases M l r)
      (Cd.el_mono _ hz t kt) hz' R)

/-- **The first component of the case analysis into `Σ z, M z` is related to the argument**: both branches have an
injection as first component, and the argument is an injection on a cover. -/
theorem recRaw_fst {z : Sec.{v, u} (sumU A.code B.code).L q h} (hz : Cd.el (sumU A.code B.code).code q h z) :
    Cd.rel (sumU A.code B.code).code (sumU A.code B.code).code q h h (Cd.sfst (recRaw M l r h z hz)) z := by
  have o := recCd_ok M
  have oS := (sumU A.code B.code).ok
  have hw := recRaw_el M l r h hz
  refine Cd.rel_loc _ _ q h h _ _ (Loc.mono (fun s k H => ?_)
    (Cd.sumc_locally (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) hz))
  have hzs : Cd.el (sumU A.code B.code).code s (K.trans k h) (rs z k) := Cd.el_mono _ hz s k
  have e1 : Cd.rel (sumU A.code B.code).code (sumU A.code B.code).code s (K.trans k h) (K.trans k h)
      (rs (Cd.sfst (recRaw M l r h z hz)) k) (Cd.sfst (rs (recRaw M l r h z hz) k)) := Cd.sfst_res hw s k
  cases H with
  | inl H =>
    obtain ⟨y, hy, R⟩ := H
    have hx := Cd.inl_el (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) hy
    have e2 : Cd.rel (recCd M) (recCd M) s (K.trans k h) (K.trans k h) (rs (recRaw M l r h z hz) k)
        (recL M l s (K.trans k h) y hy) :=
      Cd.rel_trans_self o (recRaw_rel2 M l r h (K.trans k h) k hz hx R) (recRaw_inl M l r (K.trans k h) y hy)
    have e3 := Cd.sfst_rel o (Cd.el_mono _ hw s k) (recL_el M l s (K.trans k h) y hy) e2
    exact Cd.rel_trans_self oS e1 (Cd.rel_trans_self oS e3 (Cd.rel_symm _ _ R))
  | inr H =>
    obtain ⟨y, hy, R⟩ := H
    have hx := Cd.inr_el (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) hy
    have e2 : Cd.rel (recCd M) (recCd M) s (K.trans k h) (K.trans k h) (rs (recRaw M l r h z hz) k)
        (recR M r s (K.trans k h) y hy) :=
      Cd.rel_trans_self o (recRaw_rel2 M l r h (K.trans k h) k hz hx R) (recRaw_inr M l r (K.trans k h) y hy)
    have e3 := Cd.sfst_rel o (Cd.el_mono _ hw s k) (recR_el M r s (K.trans k h) y hy) e2
    exact Cd.rel_trans_self oS e1 (Cd.rel_trans_self oS e3 (Cd.rel_symm _ _ R))

/-- The cast of the first component of the case analysis to the member of the section is related to the
argument. -/
theorem recArg_eqv (z : GEl ((gSum hℓ A B).code.res h)) :
    (glueSetoid (modelLevelE.{v, u} K) q).Eqv ((gSum hℓ A B).res h)
      (GEl.ofRaw (gSum hℓ A B).code h (Cd.sfst (recRaw M l r h z.raw z.raw_el))
        (Cd.sfst_dom (recRaw M l r h z.raw z.raw_el))) z := by
  have m : HRel (gSum hℓ A B).code.top (gSum hℓ A B).code.top q h h (Cd.sfst (recRaw M l r h z.raw z.raw_el))
      z.raw := ⟨Cd.ok_refl _ (gSum hℓ A B).code.top.ok _ _, recRaw_fst M l r h z.raw_el⟩
  have c : HRel ((gSum hℓ A B).code.res h).top ((gSum hℓ A B).code.res h).top q (K.refl q) (K.refl q)
      (GEl.ofRaw (gSum hℓ A B).code h (Cd.sfst (recRaw M l r h z.raw z.raw_el))
        (Cd.sfst_dom (recRaw M l r h z.raw z.raw_el))).val z.val :=
    (GEl.ofRaw_hrel (gSum hℓ A B).code h (Cd.sfst (recRaw M l r h z.raw z.raw_el))
      (Cd.sfst_dom (recRaw M l r h z.raw z.raw_el))).symm.trans (m.trans z.raw_hrel.symm)
  exact c.2

/-- **The value of the case analysis** at an element of the sum at a later stage: the second component of the case
analysis into `Σ z, M z`, cast along the motive to the code at the element. -/
def recEl (z : GEl ((gSum hℓ A B).code.res h)) : GEl (M.fam h z).code :=
  (glueSetoid (modelLevelE.{v, u} K) q).cast
    (A := M.fam h (GEl.ofRaw (gSum hℓ A B).code h (Cd.sfst (recRaw M l r h z.raw z.raw_el))
      (Cd.sfst_dom (recRaw M l r h z.raw z.raw_el))))
    (B := M.fam h z) (M.resp h (recArg_eqv M l r h z))
    ⟨Cd.ssnd (recRaw M l r h z.raw z.raw_el), Cd.ssnd_el (recRaw_el M l r h z.raw_el)⟩

/-- The value of the case analysis is related to the second component. -/
theorem recEl_hrel (z : GEl ((gSum hℓ A B).code.res h)) :
    HRel (famU M q h (Cd.sfst (recRaw M l r h z.raw z.raw_el)) (Cd.sfst_dom (recRaw M l r h z.raw z.raw_el)))
      (M.fam h z).code.top q (K.refl q) (K.refl q) (Cd.ssnd (recRaw M l r h z.raw z.raw_el))
      (recEl M l r h z).val :=
  HRel.coe (modelLevelE.{v, u} K).am _ _

/-- **The values of the case analysis at two stages, at elements related below, are related.** -/
theorem recEl_hrel2 {s t : K.P} (hs : K.le s p) (ht : K.le t p) (kt : K.le t s)
    (z : GEl ((gSum hℓ A B).code.res hs)) (z' : GEl ((gSum hℓ A B).code.res ht))
    (R : HRel ((gSum hℓ A B).code.res hs).top ((gSum hℓ A B).code.res ht).top t kt (K.refl t) (rs z.val kt)
      z'.val) :
    HRel (M.fam hs z).code.top (M.fam ht z').code.top t kt (K.refl t) (rs (recEl M l r hs z).val kt)
      (recEl M l r ht z').val := by
  have o := recCd_ok M
  have hw := recRaw_el M l r hs z.raw_el
  have hw' := recRaw_el M l r ht z'.raw_el
  have Rw : Cd.rel (recCd M) (recCd M) t ht ht (rs (recRaw M l r hs z.raw z.raw_el) kt)
      (recRaw M l r ht z'.raw z'.raw_el) :=
    recRaw_rel2 M l r hs ht kt z.raw_el z'.raw_el (GEl.raw_raw (gSum hℓ A B).code hs ht kt z z' R)
  have f1 : Cd.rel (sumU A.code B.code).code (sumU A.code B.code).code t ht ht
      (rs (Cd.sfst (recRaw M l r hs z.raw z.raw_el)) kt) (Cd.sfst (rs (recRaw M l r hs z.raw z.raw_el) kt)) :=
    Cd.sfst_res hw t kt
  have f2 : Cd.rel (sumU A.code B.code).code (sumU A.code B.code).code t ht ht
      (Cd.sfst (rs (recRaw M l r hs z.raw z.raw_el) kt)) (Cd.sfst (recRaw M l r ht z'.raw z'.raw_el)) :=
    Cd.sfst_rel o (Cd.el_mono _ hw t kt) hw' Rw
  have s1 := (recEl_hrel M l r hs z).symm.mono t kt
  have s2 : HRel (famU M s hs (Cd.sfst (recRaw M l r hs z.raw z.raw_el))
        (Cd.sfst_dom (recRaw M l r hs z.raw z.raw_el)))
      (famU M t ht (Cd.sfst (rs (recRaw M l r hs z.raw z.raw_el) kt))
        (Cd.sfst_dom (rs (recRaw M l r hs z.raw z.raw_el) kt))) t kt (K.refl t)
      (rs (Cd.ssnd (recRaw M l r hs z.raw z.raw_el)) kt) (Cd.ssnd (rs (recRaw M l r hs z.raw z.raw_el) kt)) :=
    ⟨fam_coh M s hs _ _ t kt _ _ f1, Cd.ssnd_res hw t kt⟩
  have s3 : HRel (famU M t ht (Cd.sfst (rs (recRaw M l r hs z.raw z.raw_el) kt))
        (Cd.sfst_dom (rs (recRaw M l r hs z.raw z.raw_el) kt)))
      (famU M t ht (Cd.sfst (recRaw M l r ht z'.raw z'.raw_el)) (Cd.sfst_dom (recRaw M l r ht z'.raw z'.raw_el)))
      t (K.refl t) (K.refl t) (Cd.ssnd (rs (recRaw M l r hs z.raw z.raw_el) kt))
      (Cd.ssnd (recRaw M l r ht z'.raw z'.raw_el)) :=
    ⟨fam_coh M t ht _ _ t (K.refl t) _ _ f2, Cd.ssnd_rel o (Cd.el_mono _ hw t kt) hw' Rw⟩
  exact (s1.trans s2).trans (s3.trans (recEl_hrel M l r ht z'))

/-- **The case analysis of the sheaf model**, with a motive over the sum. -/
def gSumRec : KripkeFunction (modelCoreE.{v, u} K) (gSum hℓ A B) M where
  f := fun {_} h z => recEl M l r h z
  resp := fun {q} h {z z'} e => (hEqv_iff _ _ _).2
    (recEl_hrel2 M l r h h (K.refl q) z z' ⟨Cd.ok_refl _ ((gSum hℓ A B).code.res h).top.ok _ _, e⟩).2
  nat := fun {_ s} h h' z => by
    have h1 : HRel (((gSum hℓ A B).code.res h).res h').top ((gSum hℓ A B).code.res (K.trans h' h)).top s
        (K.refl s) (K.refl s) (gResEl h' z).val (resR (modelCoreE.{v, u} K) h h' z).val :=
      HRel.coe (modelLevelE.{v, u} K).am ((modelCoreE.{v, u} K).resU_trans h h' (gSum hℓ A B)) (gResEl h' z).el
    exact (hEqv_iff _ _ _).2 ((gResEl_hrel h' (recEl M l r h z)).symm.trans
      (recEl_hrel2 M l r h (K.trans h' h) h' z (resR (modelCoreE.{v, u} K) h h' z)
        ((gResEl_hrel h' z).trans h1))).2

/-- **The first computation rule.** -/
theorem gSumRec_inl (a : GEl (A.code.res h)) :
    HRel (M.fam h (gInlEl A.code B.code h a)).code.top (M.fam h (gInlEl A.code B.code h a)).code.top q (K.refl q)
      (K.refl q) (recEl M l r h (gInlEl A.code B.code h a)).val (l.f h a).val := by
  have o := recCd_ok M
  have hx := Cd.inl_el (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) a.el
  have hw := recRaw_el M l r h (gInlEl A.code B.code h a).raw_el
  have hp := recL_el M l q h a.val a.el
  have Rw : Cd.rel (recCd M) (recCd M) q h h
      (recRaw M l r h (gInlEl A.code B.code h a).raw (gInlEl A.code B.code h a).raw_el)
      (recL M l q h a.val a.el) :=
    Cd.rel_trans_self o (recRaw_rel2 M l r h h (K.refl q) (gInlEl A.code B.code h a).raw_el hx
      (GEl.raw_ofRaw (gSum hℓ A B).code h hx)) (recRaw_inl M l r h a.val a.el)
  have s2 : HRel (famU M q h (Cd.sfst (recRaw M l r h (gInlEl A.code B.code h a).raw
        (gInlEl A.code B.code h a).raw_el)) (Cd.sfst_dom _))
      (famU M q h (Cd.sfst (recL M l q h a.val a.el)) (Cd.sfst_dom (recL M l q h a.val a.el))) q (K.refl q)
      (K.refl q) (Cd.ssnd (recRaw M l r h (gInlEl A.code B.code h a).raw (gInlEl A.code B.code h a).raw_el))
      (Cd.ssnd (recL M l q h a.val a.el)) :=
    ⟨fam_coh M q h _ _ q (K.refl q) _ _ (Cd.sfst_rel o hw hp Rw), Cd.ssnd_rel o hw hp Rw⟩
  have s3 : HRel (famU M q h (Cd.sfst (recL M l q h a.val a.el)) (Cd.sfst_dom (recL M l q h a.val a.el)))
      (M.fam h (gInlEl A.code B.code h a)).code.top q (K.refl q) (K.refl q) (Cd.ssnd (recL M l q h a.val a.el))
      (l.f h a).val :=
    ⟨fam_coh M q h _ _ q (K.refl q) _ _ (Cd.sfst_spair (modelLevelE.{v, u} K).am o _ hx _ (l.f h a).el),
      Cd.ssnd_spair (modelLevelE.{v, u} K).am o _ hx _ (l.f h a).el⟩
  exact (recEl_hrel M l r h (gInlEl A.code B.code h a)).symm.trans (s2.trans s3)

/-- **The second computation rule.** -/
theorem gSumRec_inr (b : GEl (B.code.res h)) :
    HRel (M.fam h (gInrEl A.code B.code h b)).code.top (M.fam h (gInrEl A.code B.code h b)).code.top q (K.refl q)
      (K.refl q) (recEl M l r h (gInrEl A.code B.code h b)).val (r.f h b).val := by
  have o := recCd_ok M
  have hx := Cd.inr_el (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) b.el
  have hw := recRaw_el M l r h (gInrEl A.code B.code h b).raw_el
  have hp := recR_el M r q h b.val b.el
  have Rw : Cd.rel (recCd M) (recCd M) q h h
      (recRaw M l r h (gInrEl A.code B.code h b).raw (gInrEl A.code B.code h b).raw_el)
      (recR M r q h b.val b.el) :=
    Cd.rel_trans_self o (recRaw_rel2 M l r h h (K.refl q) (gInrEl A.code B.code h b).raw_el hx
      (GEl.raw_ofRaw (gSum hℓ A B).code h hx)) (recRaw_inr M l r h b.val b.el)
  have s2 : HRel (famU M q h (Cd.sfst (recRaw M l r h (gInrEl A.code B.code h b).raw
        (gInrEl A.code B.code h b).raw_el)) (Cd.sfst_dom _))
      (famU M q h (Cd.sfst (recR M r q h b.val b.el)) (Cd.sfst_dom (recR M r q h b.val b.el))) q (K.refl q)
      (K.refl q) (Cd.ssnd (recRaw M l r h (gInrEl A.code B.code h b).raw (gInrEl A.code B.code h b).raw_el))
      (Cd.ssnd (recR M r q h b.val b.el)) :=
    ⟨fam_coh M q h _ _ q (K.refl q) _ _ (Cd.sfst_rel o hw hp Rw), Cd.ssnd_rel o hw hp Rw⟩
  have s3 : HRel (famU M q h (Cd.sfst (recR M r q h b.val b.el)) (Cd.sfst_dom (recR M r q h b.val b.el)))
      (M.fam h (gInrEl A.code B.code h b)).code.top q (K.refl q) (K.refl q) (Cd.ssnd (recR M r q h b.val b.el))
      (r.f h b).val :=
    ⟨fam_coh M q h _ _ q (K.refl q) _ _ (Cd.sfst_spair (modelLevelE.{v, u} K).am o _ hx _ (r.f h b).el),
      Cd.ssnd_spair (modelLevelE.{v, u} K).am o _ hx _ (r.f h b).el⟩
  exact (recEl_hrel M l r h (gInrEl A.code B.code h b)).symm.trans (s2.trans s3)

/-- **Every element of the sum is, on a cover, related to a first or to a second injection.** -/
theorem gSum_locally (z : GEl ((gSum hℓ A B).code.res h)) :
    Loc q (fun s k =>
      (∃ a : GEl (A.code.res (K.trans k h)),
        HRel ((gSum hℓ A B).code.res h).top ((gSum hℓ A B).code.res (K.trans k h)).top s k (K.refl s) (rs z.val k)
          (gInlEl A.code B.code (K.trans k h) a).val) ∨
      (∃ b : GEl (B.code.res (K.trans k h)),
        HRel ((gSum hℓ A B).code.res h).top ((gSum hℓ A B).code.res (K.trans k h)).top s k (K.refl s) (rs z.val k)
          (gInrEl A.code B.code (K.trans k h) b).val)) :=
  Loc.mono (fun s k H => H.elim
    (fun ⟨y, hy, R⟩ => Or.inl ⟨⟨y, hy⟩, ((z.raw_hrel.mono s k).trans
      (HRel.trans (b := sumU A.code B.code) ⟨Cd.ok_refl _ (sumU A.code B.code).ok _ _, R⟩
        (GEl.ofRaw_hrel (gSum hℓ A B).code (K.trans k h) _ _)))⟩)
    (fun ⟨y, hy, R⟩ => Or.inr ⟨⟨y, hy⟩, ((z.raw_hrel.mono s k).trans
      (HRel.trans (b := sumU A.code B.code) ⟨Cd.ok_refl _ (sumU A.code B.code).ok _ _, R⟩
        (GEl.ofRaw_hrel (gSum hℓ A B).code (K.trans k h) _ _)))⟩))
    (Cd.sumc_locally (modelLevelE.{v, u} K).am (sumFam_good A.code B.code) z.raw_el)

end Rec

/-! ## The case analysis along an arrow -/

section RecAlong

variable {p q : K.P} {h : K.le q p} {ℓ ℓ' : Nat} {hℓ : 1 ≤ ℓ} {A B : GU (modelLevelE.{v, u} K) p ℓ}
  {A₁ B₁ : GU (modelLevelE.{v, u} K) q ℓ} {M : KripkeFamily (modelCoreE.{v, u} K) (gSum hℓ A B) ℓ'}
  {M₁ : KripkeFamily (modelCoreE.{v, u} K) (gSum hℓ A₁ B₁) ℓ'}
  {l : KripkeSection (modelCoreE.{v, u} K) A (fun h a => M.fam h ((gInl hℓ A B).f h a))}
  {r : KripkeSection (modelCoreE.{v, u} K) B (fun h b => M.fam h ((gInr hℓ A B).f h b))}
  {l₁ : KripkeSection (modelCoreE.{v, u} K) A₁ (fun h a => M₁.fam h ((gInl hℓ A₁ B₁).f h a))}
  {r₁ : KripkeSection (modelCoreE.{v, u} K) B₁ (fun h b => M₁.fam h ((gInr hℓ A₁ B₁).f h b))}

/-- The values of two case analyses at two related elements are related at a later stage where the elements are
related to two elements at which the values are related. -/
theorem rec_along_local {s : K.P} (h' : K.le s q) (y : GEl ((gSum hℓ A B).code.res (K.trans h' h)))
    (y₁ : GEl ((gSum hℓ A₁ B₁).code.res h'))
    (R : HRel ((gSum hℓ A B).code.res (K.trans h' h)).top ((gSum hℓ A₁ B₁).code.res h').top s (K.refl s)
      (K.refl s) y.val y₁.val)
    {w : K.P} (k : K.le w s) (z : GEl ((gSum hℓ A B).code.res (K.trans k (K.trans h' h))))
    (z₁ : GEl ((gSum hℓ A₁ B₁).code.res (K.trans k h')))
    (Rz : HRel ((gSum hℓ A B).code.res (K.trans h' h)).top ((gSum hℓ A B).code.res (K.trans k (K.trans h' h))).top
      w k (K.refl w) (rs y.val k) z.val)
    (Rzz : HRel ((gSum hℓ A B).code.res (K.trans k (K.trans h' h))).top
      ((gSum hℓ A₁ B₁).code.res (K.trans k h')).top w (K.refl w) (K.refl w) z.val z₁.val)
    (Rf : HRel (M.fam (K.trans k (K.trans h' h)) z).code.top (M₁.fam (K.trans k h') z₁).code.top w (K.refl w)
      (K.refl w) (recEl M l r (K.trans k (K.trans h' h)) z).val (recEl M₁ l₁ r₁ (K.trans k h') z₁).val) :
    HRel (M.fam (K.trans h' h) y).code.top (M₁.fam h' y₁).code.top w k k
      (rs (recEl M l r (K.trans h' h) y).val k) (rs (recEl M₁ l₁ r₁ h' y₁).val k) :=
  (recEl_hrel2 M l r (K.trans h' h) (K.trans k (K.trans h' h)) k y z Rz).trans (Rf.trans
    (recEl_hrel2 M₁ l₁ r₁ h' (K.trans k h') k y₁ z₁ (((R.mono w k).symm.trans Rz).trans Rzz)).symm)

/-- **The case analyses of data that are restrictions of each other are restrictions of each other.** On the cover
where the argument is an injection, both sides are the branches by the computation rules. The hypothesis on the
motives is not used: the values of related branches have equal codes. -/
theorem gSumRec_along (cA : CodeAlong (modelCoreE.{v, u} K) h A A₁) (cB : CodeAlong (modelCoreE.{v, u} K) h B B₁)
    (cl : SectionAlong (modelCoreE.{v, u} K) h l l₁) (cr : SectionAlong (modelCoreE.{v, u} K) h r r₁) :
    FunctionAlong (modelCoreE.{v, u} K) h (gSumRec M l r) (gSumRec M₁ l₁ r₁) := by
  intro s h' y y₁ R0
  have R := (related_iff (A := (gSum hℓ A B).res (K.trans h' h)) (B := (gSum hℓ A₁ B₁).res h') y y₁).1 R0
  have EA := (codeAlong_iff h A A₁).1 cA
  have EB := (codeAlong_iff h B B₁).1 cB
  refine (related_iff (A := M.fam (K.trans h' h) y) (B := M₁.fam h' y₁) _ _).2
    (HRel.loc (Loc.mono (fun w k H => ?_) (gSum_locally (K.trans h' h) y)))
  have ES : Cd.eq (sumU A.code B.code).code (sumU A₁.code B₁.code).code w (K.trans k (K.trans h' h))
      (K.trans k h') := Cd.eq_mono _ _ q h (K.refl q) (sumU_along EA EB) w (K.trans k h')
  cases H with
  | inl H =>
    obtain ⟨a, Ra⟩ := H
    have Raa := GEl.along_hrel EA (K.trans k h') a
    have Rl := (related_iff (A := M.fam (K.trans k (K.trans h' h)) (gInlEl A.code B.code _ a))
      (B := M₁.fam (K.trans k h') (gInlEl A₁.code B₁.code _ (GEl.along EA (K.trans k h') a))) _ _).1
      (cl (K.trans k h') a (GEl.along EA (K.trans k h') a)
        ((related_iff (A := A.res (K.trans k (K.trans h' h))) (B := A₁.res (K.trans k h')) _ _).2 Raa))
    exact rec_along_local (h := h) h' y y₁ R k _ _ Ra
      (gInl_hrel A.code B.code A₁.code B₁.code (K.trans k (K.trans h' h)) (K.trans k h') (K.refl w) ES a
        (GEl.along EA (K.trans k h') a) Raa)
      ((gSumRec_inl M l r _ a).trans (Rl.trans (gSumRec_inl M₁ l₁ r₁ _ (GEl.along EA (K.trans k h') a)).symm))
  | inr H =>
    obtain ⟨b, Rb⟩ := H
    have Rbb := GEl.along_hrel EB (K.trans k h') b
    have Rr := (related_iff (A := M.fam (K.trans k (K.trans h' h)) (gInrEl A.code B.code _ b))
      (B := M₁.fam (K.trans k h') (gInrEl A₁.code B₁.code _ (GEl.along EB (K.trans k h') b))) _ _).1
      (cr (K.trans k h') b (GEl.along EB (K.trans k h') b)
        ((related_iff (A := B.res (K.trans k (K.trans h' h))) (B := B₁.res (K.trans k h')) _ _).2 Rbb))
    exact rec_along_local (h := h) h' y y₁ R k _ _ Rb
      (gInr_hrel A.code B.code A₁.code B₁.code (K.trans k (K.trans h' h)) (K.trans k h') (K.refl w) ES b
        (GEl.along EB (K.trans k h') b) Rbb)
      ((gSumRec_inr M l r _ b).trans (Rr.trans (gSumRec_inr M₁ l₁ r₁ _ (GEl.along EB (K.trans k h') b)).symm))

end RecAlong

/-! ## The structure -/

variable (K)

/-- **Binary sums of the sheaf model.** -/
def glueFullSum : FullSum (modelCoreE.{v, u} K) where
  sum := @fun _ _ hℓ A B => gSum hℓ A B
  inl := @fun _ _ hℓ A B => gInl hℓ A B
  inr := @fun _ _ hℓ A B => gInr hℓ A B
  sum_along := @fun _ _ h _ hℓ _ _ _ _ cA cB => gSum_along h hℓ cA cB
  inl_along := @fun _ _ h _ hℓ _ _ _ _ cA cB => gInl_along h hℓ cA cB
  inr_along := @fun _ _ h _ hℓ _ _ _ _ cA cB => gInr_along h hℓ cA cB
  sumRec := @fun _ _ _ _ _ _ M l r => gSumRec M l r
  sumRec_inl := @fun _ _ _ _ _ _ M l r _ h a => (gSumRec_inl M l r h a).2
  sumRec_inr := @fun _ _ _ _ _ _ M l r _ h b => (gSumRec_inr M l r h b).2
  sumRec_along := @fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cA cB _ cl cr => gSumRec_along cA cB cl cr

end SheafModel
