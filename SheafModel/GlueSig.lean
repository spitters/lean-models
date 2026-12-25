/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueFamily
import Sheaf.Glue.UniverseLaws
import Sheaf.Glue.SigmaOps

/-!
# Dependent sums of the sheaf model

The sum of a code `A` of the sheaf model and a Kripke family `B` over it is the section of the sums `Cd.sigma` of
the universe of sheaves with gluing: at a later stage, the sum of the member of `A` and of the restricted family.
Its level is always positive, so codes of level `0` are used through their codes like all others.

* `sigCd B`, `sigU B`: the sum of the universe at the stage of the family; `sigSec A B`: the section; `gSig`: the
  code of the model, with `gSig_top`.
* `toFib`, `ofFib`: the casts between the value `B.at a` of the family at an element (which has a cast along
  `resU_refl`) and the code `famU B p (K.refl p) a.val a.el` of the family of codes of the sum.
* `gPair`, `gFst`, `gSnd`: the pair and the projections, from `Cd.spair`, `Cd.sfst`, `Cd.ssnd`, with their
  characterisations `gFst_val`, `gSnd_hrel`, `gPair_fst`, `gPair_snd`.
* `gFst_along`, `gSnd_along`, `gPair_along`: the operations on two sums that are equal along an arrow.
* `glueFullSig X : FullSig (glueCore X)`.
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u} K}

/-- The level of a sum is positive. -/
theorem one_le_max_one (m : Nat) : 1 ≤ max 1 m := by
  cases m with
  | zero => exact Nat.le_refl 1
  | succ m => exact Nat.succ_le_succ (Nat.zero_le m)

theorem sig_level_pos {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) : 1 ≤ ℓ'' :=
  e ▸ one_le_max_one _

/-! ## The code -/

section Code

variable {p : K.P} {ℓ ℓ' : Nat} {A : GU X p ℓ}

/-- The code of the sum over a Kripke family, at the stage of the family. -/
abbrev sigCd (B : KripkeFamily (glueCore X) A ℓ') :
    Cd X.Bs p (Cd.SgL A.Dom (fun q h x d => (famU B q h x d).L)) :=
  .sigma A.Dom A.code.top.code (fun q h x d => (famU B q h x d).code)

theorem sigCd_ok (B : KripkeFamily (glueCore X) A ℓ') : (sigCd B).Ok := fam_ok B

/-- The sum over a Kripke family as a code of the universe. -/
def sigU (B : KripkeFamily (glueCore X) A ℓ') : UCode X.Bs p := ⟨_, sigCd B, sigCd_ok B⟩

/-- Two families related by `FamilyAlong` over equal codes have equal sums. -/
theorem sigCd_eq {q : K.P} {h : K.le q p} {A₁ : GU X q ℓ} {B : KripkeFamily (glueCore X) A ℓ'}
    {B₁ : KripkeFamily (glueCore X) A₁ ℓ'} (E : Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q))
    (H : FamilyAlong (glueCore X) h B B₁) : Cd.eq (sigCd B) (sigCd B₁) q h (K.refl q) :=
  Cd.sigma_congr X.am (sigCd_ok B) (sigCd_ok B₁) E (fam_along E H)

variable (A)

/-- **The section of the sums**: at a later stage, the sum of the restricted family. -/
def sigSec (B : KripkeFamily (glueCore X) A ℓ') : GCode X p where
  sec := fun _ k => sigU (B.sub k)
  coh := fun s k t kt => sigCd_eq (A := A.res k) (A₁ := A.res (K.trans kt k)) (h := kt) (A.code.coh s k t kt)
    (B.sub_along k kt)

/-- **The sum of the sheaf model**, a code of a positive level. -/
def gSig {ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) (B : KripkeFamily (glueCore X) A ℓ') : GU X p ℓ'' :=
  GU.ofCode (sig_level_pos e) (sigSec A B)

/-- The code of the sum at the stage is the sum of the universe over the family. -/
theorem gSig_top {ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) (B : KripkeFamily (glueCore X) A ℓ') :
    (gSig A e B).code.top = sigU B :=
  rfl

variable {A}

/-- The raw element of an element of the sum, with the type of the local values of the sum of the universe. -/
abbrev GEl.sv {B : KripkeFamily (glueCore X) A ℓ'} (x : GEl (sigSec A B)) :
    Sec.{v, u} (Cd.SgL A.Dom (fun q h x d => (famU B q h x d).L)) p (K.refl p) :=
  x.val

/-- An element of the sum of the model is an element of the sum of the universe. -/
theorem sigEl {B : KripkeFamily (glueCore X) A ℓ'} (x : GEl (sigSec A B)) : Cd.el (sigCd B) p (K.refl p) x.sv :=
  x.el

end Code

/-! ## The value of a family at an element and the family of codes -/

section Fib

variable {p : K.P} {ℓ ℓ' : Nat} {A : GU X p ℓ} (B : KripkeFamily (glueCore X) A ℓ')

/-- An element is related to its cast into the restriction along the identity. -/
theorem atR_hrel (a : GEl A.code) :
    HRel A.code.top (A.code.res (K.refl p)).top p (K.refl p) (K.refl p) a.val (atR (glueCore X) (A := A) a).val :=
  HRel.coe X.am _ a.el

/-- The value of the family at an element is the code of the family of codes at its raw element. -/
theorem at_eq (a : GEl A.code) :
    Cd.eq (B.at a).code.top.code (famU B p (K.refl p) a.val a.el).code p (K.refl p) (K.refl p) :=
  B.resp (K.refl p) (x := atR (glueCore X) (A := A) a) (y := GEl.ofRaw A.code (K.refl p) a.val a.el)
    ((atR_hrel a).symm.trans (GEl.ofRaw_hrel A.code (K.refl p) a.val a.el)).2

/-- The codes of the family of codes at two related raw elements of the stage are equal. -/
theorem famU_eq {x x' : Sec.{v, u} A.code.top.L p (K.refl p)} (d : A.Dom p (K.refl p) x)
    (d' : A.Dom p (K.refl p) x') (r : Cd.rel A.code.top.code A.code.top.code p (K.refl p) (K.refl p) x x') :
    Cd.eq (famU B p (K.refl p) x d).code (famU B p (K.refl p) x' d').code p (K.refl p) (K.refl p) :=
  fam_eq2 B (K.refl p) (K.refl p) (K.refl p) (K.refl p) d d' r

/-- An element of the value of the family at `a`, as a raw element of the code of the family of codes: the cast. -/
def toFib (a : GEl A.code) (b : GEl (B.at a).code) : Sec.{v, u} (famU B p (K.refl p) a.val a.el).L p (K.refl p) :=
  Cd.coe X.am (B.at a).code.top.ok (famU B p (K.refl p) a.val a.el).ok (at_eq B a) b.val b.el

theorem toFib_el (a : GEl A.code) (b : GEl (B.at a).code) :
    Cd.el (famU B p (K.refl p) a.val a.el).code p (K.refl p) (toFib B a b) :=
  Cd.coe_el X.am (B.at a).code.top.ok (famU B p (K.refl p) a.val a.el).ok (at_eq B a) b.el

theorem toFib_hrel (a : GEl A.code) (b : GEl (B.at a).code) :
    HRel (B.at a).code.top (famU B p (K.refl p) a.val a.el) p (K.refl p) (K.refl p) b.val (toFib B a b) :=
  HRel.coe X.am (at_eq B a) b.el

/-- A raw element of the code of the family of codes at `a`, as an element of the value of the family: the cast
back. -/
def ofFib (a : GEl A.code) (y : Sec.{v, u} (famU B p (K.refl p) a.val a.el).L p (K.refl p))
    (hy : Cd.el (famU B p (K.refl p) a.val a.el).code p (K.refl p) y) : GEl (B.at a).code :=
  ⟨Cd.coe X.am (famU B p (K.refl p) a.val a.el).ok (B.at a).code.top.ok (Cd.eq_symm _ _ (at_eq B a)) y hy,
    Cd.coe_el X.am (famU B p (K.refl p) a.val a.el).ok (B.at a).code.top.ok (Cd.eq_symm _ _ (at_eq B a)) hy⟩

theorem ofFib_hrel (a : GEl A.code) (y : Sec.{v, u} (famU B p (K.refl p) a.val a.el).L p (K.refl p))
    (hy : Cd.el (famU B p (K.refl p) a.val a.el).code p (K.refl p) y) :
    HRel (famU B p (K.refl p) a.val a.el) (B.at a).code.top p (K.refl p) (K.refl p) y (ofFib B a y hy).val :=
  HRel.coe X.am (Cd.eq_symm _ _ (at_eq B a)) hy

end Fib

/-! ## The pair and the projections -/

section Ops

variable {p : K.P} {ℓ ℓ' : Nat} {A : GU X p ℓ} {B : KripkeFamily (glueCore X) A ℓ'}

/-- The pair. -/
def gPair (a : GEl A.code) (b : GEl (B.at a).code) : GEl (sigSec A B) :=
  ⟨Cd.spair X.am (sigCd_ok B) a.val a.el (toFib B a b) (toFib_el B a b),
    Cd.spair_el X.am (sigCd_ok B) a.val a.el (toFib B a b) (toFib_el B a b)⟩

/-- The first projection. -/
def gFst (x : GEl (sigSec A B)) : GEl A.code :=
  ⟨Cd.sfst x.sv, Cd.sfst_el (sigCd_ok B) x.sv⟩

/-- The second projection: the cast of the second component. -/
def gSnd (x : GEl (sigSec A B)) : GEl (B.at (gFst x)).code :=
  ofFib B (gFst x) (Cd.ssnd x.sv) (Cd.ssnd_el (sigEl x))

/-- The first projection is the first component at the stage. -/
theorem gFst_val (x : GEl (sigSec A B)) : (gFst x).val = Cd.sfst x.sv :=
  rfl

/-- **The first projection respects the relation.** -/
theorem gFst_hrel (x x' : GEl (sigSec A B))
    (R : HRel (sigU B) (sigU B) p (K.refl p) (K.refl p) x.sv x'.sv) :
    HRel A.code.top A.code.top p (K.refl p) (K.refl p) (gFst x).val (gFst x').val :=
  ⟨Cd.ok_refl _ A.code.top.ok _ _, Cd.sfst_rel (sigCd_ok B) (sigEl x) (sigEl x') R.2⟩

/-- **The second projection is related to the second component**, between the value of the family at the first
projection and the code of the family of codes. -/
theorem gSnd_hrel (x : GEl (sigSec A B)) :
    HRel (B.at (gFst x)).code.top (famU B p (K.refl p) (Cd.sfst x.sv) (Cd.sfst_dom x.sv)) p (K.refl p)
      (K.refl p) (gSnd x).val (Cd.ssnd x.sv) :=
  (ofFib_hrel B (gFst x) (Cd.ssnd x.sv) (Cd.ssnd_el (sigEl x))).symm

/-- The first projection of a pair. -/
theorem gPair_fst (a : GEl A.code) (b : GEl (B.at a).code) :
    HRel A.code.top A.code.top p (K.refl p) (K.refl p) (gFst (gPair a b)).val a.val :=
  ⟨Cd.ok_refl _ A.code.top.ok _ _, Cd.sfst_spair X.am (sigCd_ok B) a.val a.el (toFib B a b) (toFib_el B a b)⟩

/-- The second component of a pair is related to the second argument. -/
theorem gPair_ssnd (a : GEl A.code) (b : GEl (B.at a).code) :
    HRel (famU B p (K.refl p) (Cd.sfst (gPair a b).sv) (Cd.sfst_dom (gPair a b).sv)) (B.at a).code.top p
      (K.refl p) (K.refl p) (Cd.ssnd (gPair a b).sv) b.val := by
  have s1 : HRel (famU B p (K.refl p) (Cd.sfst (gPair a b).sv) (Cd.sfst_dom (gPair a b).sv))
      (famU B p (K.refl p) a.val a.el) p (K.refl p) (K.refl p) (Cd.ssnd (gPair a b).sv) (toFib B a b) :=
    ⟨famU_eq B _ _ (gPair_fst a b).2,
      Cd.ssnd_spair X.am (sigCd_ok B) a.val a.el (toFib B a b) (toFib_el B a b)⟩
  exact s1.trans (toFib_hrel B a b).symm

/-- The second projection of a pair. -/
theorem gPair_snd (a : GEl A.code) (b : GEl (B.at a).code) :
    HRel (B.at (gFst (gPair a b))).code.top (B.at a).code.top p (K.refl p) (K.refl p) (gSnd (gPair a b)).val
      b.val :=
  (gSnd_hrel (gPair a b)).trans (gPair_ssnd a b)

/-- `η`: the pair of the projections. -/
theorem gPair_eta (x : GEl (sigSec A B)) :
    HRel (sigU B) (sigU B) p (K.refl p) (K.refl p) (gPair (gFst x) (gSnd x)).sv x.sv := by
  have s : HRel (famU B p (K.refl p) (Cd.sfst x.sv) (Cd.sfst_dom x.sv))
      (famU B p (K.refl p) (Cd.sfst x.sv) (Cd.sfst_dom x.sv)) p (K.refl p) (K.refl p) (Cd.ssnd x.sv)
      (toFib B (gFst x) (gSnd x)) :=
    (gSnd_hrel x).symm.trans (toFib_hrel B (gFst x) (gSnd x))
  have r := Cd.spair_rel X.am (sigCd_ok B) (Cd.sfst x.sv) (Cd.sfst_el (sigCd_ok B) x.sv) (Cd.ssnd x.sv)
    (Cd.ssnd_el (sigEl x)) (Cd.sfst x.sv) (Cd.sfst_el (sigCd_ok B) x.sv) (toFib B (gFst x) (gSnd x))
    (toFib_el B (gFst x) (gSnd x)) (Cd.el_rel _ (Cd.sfst_el (sigCd_ok B) x.sv)) s.2
  have e := Cd.spair_eta X.am (sigCd_ok B) (sigEl x)
  have o := Cd.ok_refl _ (sigCd_ok B) p (K.refl p)
  exact HRel.symm (a := sigU B) (b := sigU B) (HRel.trans (a := sigU B) (b := sigU B) (c := sigU B) ⟨o, e⟩ ⟨o, r⟩)

end Ops

/-! ## The operations along an arrow -/

section Along

variable {p q : K.P} {h : K.le q p} {ℓ ℓ' : Nat} {A : GU X p ℓ} {A₁ : GU X q ℓ}
  {B : KripkeFamily (glueCore X) A ℓ'} {B₁ : KripkeFamily (glueCore X) A₁ ℓ'}
  (E : Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q)) (H : FamilyAlong (glueCore X) h B B₁)

include E H

/-- The first components, at the later stage, of two elements of two sums that are related along the arrow. -/
theorem sfst_along (x : GEl (sigSec A B)) (x₁ : GEl (sigSec A₁ B₁))
    (R : HRel (sigU B) (sigU B₁) q h (K.refl q) (rs x.sv h) x₁.sv) :
    Cd.rel A.code.top.code A₁.code.top.code q h (K.refl q) (Cd.sfst (rs x.sv h)) (Cd.sfst x₁.sv) :=
  Cd.sigma_rel_fst (sigCd_eq E H) (Cd.el_mono _ (sigEl x) q h) (sigEl x₁) R.2

/-- **The first projections of two elements related along the arrow are related along it.** -/
theorem gFst_along (x : GEl (sigSec A B)) (x₁ : GEl (sigSec A₁ B₁))
    (R : HRel (sigU B) (sigU B₁) q h (K.refl q) (rs x.sv h) x₁.sv) :
    HRel A.code.top A₁.code.top q h (K.refl q) (rs (gFst x).val h) (gFst x₁).val := by
  have r1 : HRel A.code.top A.code.top q h h (rs (Cd.sfst x.sv) h) (Cd.sfst (rs x.sv h)) :=
    ⟨Cd.ok_refl _ A.code.top.ok _ _, Cd.sfst_res (sigEl x) q h⟩
  have r2 : HRel A.code.top A₁.code.top q h (K.refl q) (Cd.sfst (rs x.sv h)) (Cd.sfst x₁.sv) :=
    ⟨E, sfst_along E H x x₁ R⟩
  exact r1.trans r2

/-- **The second projections of two elements related along the arrow are related along it.** -/
theorem gSnd_along (x : GEl (sigSec A B)) (x₁ : GEl (sigSec A₁ B₁))
    (R : HRel (sigU B) (sigU B₁) q h (K.refl q) (rs x.sv h) x₁.sv) :
    HRel (B.at (gFst x)).code.top (B₁.at (gFst x₁)).code.top q h (K.refl q) (rs (gSnd x).val h) (gSnd x₁).val := by
  have s1 : HRel (B.at (gFst x)).code.top (famU B p (K.refl p) (Cd.sfst x.sv) (Cd.sfst_dom x.sv)) q h h
      (rs (gSnd x).val h) (rs (Cd.ssnd x.sv) h) :=
    (gSnd_hrel x).mono q h
  have s2 : HRel (famU B p (K.refl p) (Cd.sfst x.sv) (Cd.sfst_dom x.sv))
      (famU B q h (Cd.sfst (rs x.sv h)) (Cd.sfst_dom (rs x.sv h))) q h (K.refl q) (rs (Cd.ssnd x.sv) h)
      (Cd.ssnd (rs x.sv h)) :=
    ⟨fam_coh B p (K.refl p) _ _ q h _ _ (Cd.sfst_res (sigEl x) q h), Cd.ssnd_res (sigEl x) q h⟩
  have s3 : HRel (famU B q h (Cd.sfst (rs x.sv h)) (Cd.sfst_dom (rs x.sv h)))
      (famU B₁ q (K.refl q) (Cd.sfst x₁.sv) (Cd.sfst_dom x₁.sv)) q (K.refl q) (K.refl q)
      (Cd.ssnd (rs x.sv h)) (Cd.ssnd x₁.sv) :=
    ⟨fam_along E H q (K.refl q) _ _ _ _ (sfst_along E H x x₁ R),
      Cd.sigma_rel_snd (sigCd_ok B) (sigCd_ok B₁) (sigCd_eq E H) (Cd.el_mono _ (sigEl x) q h) (sigEl x₁) R.2⟩
  exact (s1.trans s2).trans (s3.trans (gSnd_hrel x₁).symm)

/-- **The pairs of two pairs of elements related along the arrow are related along it.** -/
theorem gPair_along (a : GEl A.code) (b : GEl (B.at a).code) (a₁ : GEl A₁.code) (b₁ : GEl (B₁.at a₁).code)
    (ra : HRel A.code.top A₁.code.top q h (K.refl q) (rs a.val h) a₁.val)
    (rb : HRel (B.at a).code.top (B₁.at a₁).code.top q h (K.refl q) (rs b.val h) b₁.val) :
    HRel (sigU B) (sigU B₁) q h (K.refl q) (rs (gPair a b).sv h) (gPair a₁ b₁).sv := by
  have ES := sigCd_eq E H
  have hz : Cd.el (sigCd B) q h (rs (gPair a b).sv h) := Cd.el_mono _ (sigEl (gPair a b)) q h
  have c : HRel (sigU B) (sigU B₁) q h (K.refl q) (rs (gPair a b).sv h)
      (Cd.coe X.am (sigCd_ok B) (sigCd_ok B₁) ES _ hz) := HRel.coe (a := sigU B) (b := sigU B₁) X.am ES hz
  have hz' : Cd.el (sigCd B₁) q (K.refl q) (Cd.coe X.am (sigCd_ok B) (sigCd_ok B₁) ES _ hz) :=
    Cd.coe_el X.am (sigCd_ok B) (sigCd_ok B₁) ES hz
  -- the first components
  have f0 : Cd.rel A.code.top.code A₁.code.top.code q h (K.refl q) (Cd.sfst (rs (gPair a b).sv h))
      (Cd.sfst (Cd.coe X.am (sigCd_ok B) (sigCd_ok B₁) ES _ hz)) :=
    Cd.sigma_rel_fst ES hz hz' c.2
  have fz : HRel A.code.top A.code.top q h h (rs a.val h) (Cd.sfst (rs (gPair a b).sv h)) :=
    HRel.symm ⟨Cd.ok_refl _ A.code.top.ok _ _, Cd.rel_trans_self A.code.top.ok
      (Cd.rel_symm _ _ (Cd.sfst_res (sigEl (gPair a b)) q h)) (Cd.rel_mono _ _ p _ _ _ _ (gPair_fst a b).2 q h)⟩
  have f1 : HRel A₁.code.top A₁.code.top q (K.refl q) (K.refl q)
      (Cd.sfst (Cd.coe X.am (sigCd_ok B) (sigCd_ok B₁) ES _ hz)) (Cd.sfst (gPair a₁ b₁).sv) :=
    (HRel.symm (a := A.code.top) (b := A₁.code.top) ⟨E, f0⟩).trans
      (fz.symm.trans (ra.trans (gPair_fst a₁ b₁).symm))
  -- the second components
  have g0 : HRel (famU B q h (Cd.sfst (rs (gPair a b).sv h)) (Cd.sfst_dom (rs (gPair a b).sv h)))
      (famU B₁ q (K.refl q) (Cd.sfst (Cd.coe X.am (sigCd_ok B) (sigCd_ok B₁) ES _ hz))
        (Cd.sfst_dom (Cd.coe X.am (sigCd_ok B) (sigCd_ok B₁) ES _ hz))) q (K.refl q) (K.refl q)
      (Cd.ssnd (rs (gPair a b).sv h)) (Cd.ssnd (Cd.coe X.am (sigCd_ok B) (sigCd_ok B₁) ES _ hz)) :=
    ⟨fam_along E H q (K.refl q) _ _ _ _ f0, Cd.sigma_rel_snd (sigCd_ok B) (sigCd_ok B₁) ES hz hz' c.2⟩
  have g1 : HRel (famU B p (K.refl p) (Cd.sfst (gPair a b).sv) (Cd.sfst_dom (gPair a b).sv))
      (famU B q h (Cd.sfst (rs (gPair a b).sv h)) (Cd.sfst_dom (rs (gPair a b).sv h))) q h (K.refl q)
      (rs (Cd.ssnd (gPair a b).sv) h) (Cd.ssnd (rs (gPair a b).sv h)) :=
    ⟨fam_coh B p (K.refl p) _ _ q h _ _ (Cd.sfst_res (sigEl (gPair a b)) q h),
      Cd.ssnd_res (sigEl (gPair a b)) q h⟩
  have g2 : HRel (famU B p (K.refl p) (Cd.sfst (gPair a b).sv) (Cd.sfst_dom (gPair a b).sv)) (B.at a).code.top
      q h h (rs (Cd.ssnd (gPair a b).sv) h) (rs b.val h) :=
    (gPair_ssnd a b).mono q h
  have g3 := gPair_ssnd a₁ b₁
  have r₂ := (g0.symm.trans (g1.symm.trans (g2.trans (rb.trans g3.symm)))).2
  exact c.trans (b := sigU B₁) (c := sigU B₁) ⟨Cd.ok_refl _ (sigCd_ok B₁) _ _,
    Cd.srel_intro (sigCd_ok B₁) hz' (sigEl (gPair a₁ b₁)) f1.2 r₂⟩

end Along

/-! ## The structure -/

variable (X)

/-- Dependent sums of the sheaf model. -/
def glueFullSig : FullSig (glueCore X) where
  sig := fun e A B => gSig A e B
  pair := @fun _ _ _ _ _ _ _ a b => gPair a b
  fst := @fun _ _ _ _ _ _ _ x => gFst x
  snd := @fun _ _ _ _ _ _ _ x => gSnd x
  sig_along := @fun _ _ h _ _ _ e A A₁ B B₁ cA cB =>
    (codeAlong_iff h (gSig A e B) (gSig A₁ e B₁)).2 (sigCd_eq ((codeAlong_iff h A A₁).1 cA) cB)
  pair_along := @fun _ _ h _ _ _ e A A₁ B B₁ cA cB a b a₁ b₁ ra rb =>
    (elAlong_iff h (A := gSig A e B) (A₁ := gSig A₁ e B₁) _ _).2
      (gPair_along ((codeAlong_iff h A A₁).1 cA) cB a b a₁ b₁ ((elAlong_iff h (A := A) (A₁ := A₁) a a₁).1 ra)
        ((elAlong_iff h (A := B.at a) (A₁ := B₁.at a₁) b b₁).1 rb))
  fst_along := @fun _ _ h _ _ _ e A A₁ B B₁ cA cB x x₁ r =>
    (elAlong_iff h (A := A) (A₁ := A₁) _ _).2
      (gFst_along ((codeAlong_iff h A A₁).1 cA) cB x x₁
        ((elAlong_iff h (A := gSig A e B) (A₁ := gSig A₁ e B₁) x x₁).1 r))
  snd_along := @fun _ _ h _ _ _ e A A₁ B B₁ cA cB x x₁ r =>
    (elAlong_iff h (A := B.at (gFst x)) (A₁ := B₁.at (gFst x₁)) _ _).2
      (gSnd_along ((codeAlong_iff h A A₁).1 cA) cB x x₁
        ((elAlong_iff h (A := gSig A e B) (A₁ := gSig A₁ e B₁) x x₁).1 r))
  fst_pair := @fun _ _ _ _ _ _ _ a b => (gPair_fst a b).2
  snd_pair := @fun _ _ _ _ _ _ B a b =>
    (related_iff (A := B.at (gFst (gPair a b))) (B := B.at a) _ _).2 (gPair_snd a b)
  pair_eta := @fun _ _ _ _ _ _ _ x => (gPair_eta x).2

variable {X}

/-- The code at the stage of the sum of the structure is the sum of the universe over the family of codes. -/
theorem glueFullSig_top {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) (A : GU X p ℓ)
    (B : KripkeFamily (glueCore X) A ℓ') : ((glueFullSig X).sig e A B).code.top.code = sigCd B :=
  rfl

/-- The projections and the pair of the structure are `gFst`, `gSnd` and `gPair`. -/
theorem glueFullSig_ops {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : GU X p ℓ}
    {B : KripkeFamily (glueCore X) A ℓ'} (x : GEl (sigSec A B)) (a : GEl A.code) (b : GEl (B.at a).code) :
    (glueFullSig X).fst e x = gFst x ∧ (glueFullSig X).snd e x = gSnd x ∧ (glueFullSig X).pair e a b = gPair a b :=
  ⟨rfl, rfl, rfl⟩

end SheafModel
