/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueLevel
import Sheaf.Glue.UniverseLaws
import Sheaf.Glue.SigmaOps
import Sheaf.Glue.Quotient

/-!
# The natural numbers of the sheaf model

The code of the natural numbers of the sheaf model is the base code `natT` of the level of the model: the constant
sheaf of `Nat`. Its elements are the locally constant sections: every element is a numeral on a cover
(`nat_locally_num`), and two numerals of different value are related exactly where the empty sieve covers.

* `natU`, `natCode`, `gNat`: the code; `numRaw`, `gNum`: the numerals; `NRel`: the relation of raw elements, between
  the codes at two stages.
* `succRaw`, `gSucc`: the successor, the case analysis of the constant sheaf (`Sheaf.Glue.constCase`) into the code
  itself with the numeral `a + 1` as the branch of `a`.
* `recIter`: the iteration of the step of a recursion on the base case, at a numeral, by recursion on its value in
  the metatheory; `recIter_coh`, `recIter_along`: it commutes with restriction and respects the relations of the
  class.
* `recW`: the recursor at an element that is a numeral only on a cover. The universe has the case analysis into one
  code only, so the motive is eliminated through the sum `Σ n, M n` (`recCd`): the branch of `a` is the pair of the
  numeral and of the iteration (`recPair`). The first projection is related to the argument (`recW_fst`), on the
  cover where it is a numeral; the value of the recursor is the cast of the second projection (`recFn`).
* `recFn_spec`: where the argument is the numeral `a`, the recursor is the iteration at `a`. Every clause of the
  class follows from it by the local character of the relations.
* `glueFullNat K Goal hG : FullNat Goal (modelCore K)`, for a proposition `Goal` that holds wherever the empty sieve
  covers a stage.
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue

variable (K : BasePreorder.{v}) [Topology K] [XE : ExtraBase.{v, u} K]

/-! The auxiliary declarations are in the namespace `SheafModel.NatModel`; only `glueFullNat` is outside. -/

namespace NatModel

/-! ## The code, the relation of raw elements, the numerals -/

section Code

/-- The base family of the constant sheaf of the natural numbers. -/
abbrev natB : Base.{v, u} K :=
  Base.const.{v, u} XN.{max v u}

/-- The raw elements of the natural numbers at a stage `q` below the stage `p` of the code. -/
abbrev NSec (p q : K.P) (h : K.le q p) : Type (max v u) :=
  Sec.{v, u} ((natB.{v, u} K).L (p := p) PUnit.unit) q h

variable {K}

/-- The relation of two raw elements of the natural numbers, of the codes at two stages. -/
abbrev NRel {p p' : K.P} (q : K.P) (h : K.le q p) (h' : K.le q p') (x : NSec.{v, u} K p q h)
    (y : NSec.{v, u} K p' q h') : Prop :=
  (natB.{v, u} K).r PUnit.unit PUnit.unit q h h' x y

/-- The elements of the natural numbers among the raw elements. -/
abbrev NElem {p : K.P} (q : K.P) (h : K.le q p) (x : NSec.{v, u} K p q h) : Prop :=
  Base.Strict.el (Bs := natB.{v, u} K) PUnit.unit q h x

omit XE in
/-- The codes of the natural numbers at two stages are equal. -/
theorem natE {p p' : K.P} (q : K.P) (h : K.le q p) (h' : K.le q p') :
    (natB.{v, u} K).e (p := p) (p' := p') PUnit.unit PUnit.unit q h h' :=
  Loc.unit fun _ _ => rfl

omit XE in
theorem NRel.symm {p p' : K.P} {q : K.P} {h : K.le q p} {h' : K.le q p'} {x : NSec.{v, u} K p q h}
    {y : NSec.{v, u} K p' q h'} (r : NRel q h h' x y) : NRel q h' h y x :=
  (natB.{v, u} K).r_symm r

omit XE in
theorem NRel.trans {p p' p'' : K.P} {q : K.P} {h : K.le q p} {h' : K.le q p'} {h'' : K.le q p''}
    {x : NSec.{v, u} K p q h} {y : NSec.{v, u} K p' q h'} {z : NSec.{v, u} K p'' q h''} (r : NRel q h h' x y)
    (r' : NRel q h' h'' y z) : NRel q h h'' x z :=
  (natB.{v, u} K).rT (natE q h h') (natE q h' h'') r r'

omit XE in
theorem NRel.mono {p p' : K.P} {q : K.P} {h : K.le q p} {h' : K.le q p'} {x : NSec.{v, u} K p q h}
    {y : NSec.{v, u} K p' q h'} (r : NRel q h h' x y) (s : K.P) (k : K.le s q) :
    NRel s (K.trans k h) (K.trans k h') (rs x k) (rs y k) :=
  (natB.{v, u} K).r_mono r s k

omit XE in
theorem NRel.loc {p p' : K.P} {q : K.P} {h : K.le q p} {h' : K.le q p'} {x : NSec.{v, u} K p q h}
    {y : NSec.{v, u} K p' q h'}
    (H : Loc q (fun s k => NRel s (K.trans k h) (K.trans k h') (rs x k) (rs y k))) : NRel q h h' x y :=
  (natB.{v, u} K).r_loc H

variable (K)

/-- The code of the natural numbers in the universe of sheaves, at a stage. -/
def natU (s : K.P) : UCode (modelBase.{v, u} K) s :=
  ⟨_, Cd.base (natT.{v, u} K s), fun _ _ => Loc.unit fun _ _ => rfl⟩

/-- **The section of the codes of the natural numbers.** -/
def natCode (p : K.P) : GCode (modelLevelE.{v, u} K) p where
  sec := fun s _ => natU.{v, u} K s
  coh := fun _ _ _ _ => Loc.unit fun _ _ => rfl

/-- **The code of the natural numbers of the sheaf model**, in level `1`. -/
def gNat (p : K.P) : GU (modelLevelE.{v, u} K) p 1 :=
  GU.ofCode (Nat.le_refl 1) (natCode.{v, u} K p)

variable {K}

/-- Related raw elements of the natural numbers are related elements of the codes, and the codes are equal. -/
theorem natHRel {p p' : K.P} {q : K.P} {h : K.le q p} {h' : K.le q p'} {x : NSec.{v, u} K p q h}
    {y : NSec.{v, u} K p' q h'} (r : NRel q h h' x y) : HRel (natU.{v, u} K p) (natU.{v, u} K p') q h h' x y :=
  ⟨natE q h h', r⟩

/-- The numeral of a natural number as a raw element. -/
def numRaw (a : Nat) {p : K.P} (q : K.P) (h : K.le q p) : NSec.{v, u} K p q h :=
  Base.constEl.{v, u} (X := XN.{max v u}) (i := PUnit.unit) ⟨a⟩ q h

omit XE in
theorem numRaw_el (a : Nat) {p : K.P} (q : K.P) (h : K.le q p) : NElem q h (numRaw.{v, u} a q h) :=
  Base.constEl_el.{v, u} (X := XN.{max v u}) (i := PUnit.unit) ⟨a⟩ q h

omit XE in
/-- The numerals of one value at two stages are related. -/
theorem numRaw_rel (a : Nat) {p p' : K.P} (q : K.P) (h : K.le q p) (h' : K.le q p') :
    NRel q h h' (numRaw.{v, u} a q h) (numRaw.{v, u} a q h') :=
  (Base.const_r_constEl.{v, u} (X := XN.{max v u}) (i := PUnit.unit) ⟨a⟩ ⟨a⟩ q h h').2 (Loc.unit fun _ _ => rfl)

omit XE in
/-- Two related numerals have equal values on a cover. -/
theorem numRaw_inj {a b : Nat} {p p' : K.P} {q : K.P} {h : K.le q p} {h' : K.le q p'}
    (r : NRel q h h' (numRaw.{v, u} a q h) (numRaw.{v, u} b q h')) : Loc q (fun _ _ => a = b) :=
  Loc.mono (fun _ _ A => congrArg ULift.down A)
    ((Base.const_r_constEl.{v, u} (X := XN.{max v u}) (i := PUnit.unit) ⟨a⟩ ⟨b⟩ q h h').1 r)

omit XE in
/-- **Every element of the natural numbers is a numeral on a cover.** -/
theorem nat_locally_num {p : K.P} (q : K.P) (h : K.le q p) (x : NSec.{v, u} K p q h) (hx : NElem q h x) :
    Loc q (fun s k => ∃ a : Nat, NRel s (K.trans k h) (K.trans k h) (rs x k) (numRaw.{v, u} a s (K.trans k h))) :=
  Loc.mono (fun _ _ G => G.elim fun a A => ⟨a.down, A⟩)
    (Base.const_locally_const.{v, u} (X := XN.{max v u}) (i := PUnit.unit) q h x hx)

variable (K)

/-- **The numerals** as elements of the code. -/
def gNum (p : K.P) (a : Nat) : GEl (natCode.{v, u} K p) :=
  ⟨numRaw.{v, u} a p (K.refl p), numRaw_el.{v, u} a p (K.refl p)⟩

/-- The numeral at a later stage, as an element of the restricted code. -/
def numAt {p q : K.P} (h : K.le q p) (a : Nat) : GEl ((gNat.{v, u} K p).res h).code :=
  ⟨numRaw.{v, u} a q (K.refl q), numRaw_el.{v, u} a q (K.refl q)⟩

/-- **Related numerals have equal values, up to a proposition that holds where the empty sieve covers.** -/
theorem gNum_inj (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) (p : K.P) (a b : Nat)
    (r : NRel p (K.refl p) (K.refl p) (gNum.{v, u} K p a).val (gNum.{v, u} K p b).val) (f : a = b → Goal) : Goal :=
  match Nat.decEq a b with
  | isTrue e => f e
  | isFalse ne => hG p (Loc.mono (fun _ _ A => ne A) (numRaw_inj r))

end Code

/-! ## The successor -/

section Succ

variable {K}

/-- The code of the natural numbers at a stage as a target of the case analysis. -/
def natTgt (p : K.P) : LE.Target.{v, u} ((natB.{v, u} K).L (p := p) PUnit.unit) :=
  Cd.qTarget (modelAmalg.{v, u} K) (natU.{v, u} K p).ok

/-- The branches of the successor: the numeral of the next value. -/
def succCases (p : K.P) : ConstCases.{v, u} (natTgt.{v, u} p) XN.{max v u} PUnit.unit where
  f := fun a t k => numRaw.{v, u} (a.down + 1) t k
  f_el := fun a t k => numRaw_el.{v, u} (a.down + 1) t k
  f_res := fun a _ k u ku => numRaw_rel.{v, u} (a.down + 1) u (K.trans ku k) (K.trans ku k)

variable {p : K.P} {q : K.P} {h : K.le q p}

/-- **The successor on the raw elements**: the case analysis of the constant sheaf. -/
def succRaw (x : NSec.{v, u} K p q h) (hx : NElem q h x) : NSec.{v, u} K p q h :=
  constCase (succCases.{v, u} p) x hx

theorem succRaw_el {x : NSec.{v, u} K p q h} (hx : NElem q h x) : NElem q h (succRaw x hx) :=
  constCase_el (succCases.{v, u} p) hx

theorem succRaw_rel {x y : NSec.{v, u} K p q h} (hx : NElem q h x) (hy : NElem q h y) (r : NRel q h h x y) :
    NRel q h h (succRaw x hx) (succRaw y hy) :=
  constCase_resp (succCases.{v, u} p) hx hy r

/-- The successor of a numeral. -/
theorem succRaw_num (a : Nat) :
    NRel q h h (succRaw (numRaw.{v, u} a q h) (numRaw_el.{v, u} a q h)) (numRaw.{v, u} (a + 1) q h) :=
  constCase_constEl (succCases.{v, u} p) (q := q) (h := h) ⟨a⟩

theorem succRaw_res {x : NSec.{v, u} K p q h} (hx : NElem q h x) (s : K.P) (k : K.le s q) :
    NRel s (K.trans k h) (K.trans k h) (rs (succRaw x hx) k)
      (succRaw (rs x k) (Base.Strict.el_mono (Bs := natB.{v, u} K) hx s k)) :=
  constCase_res (succCases.{v, u} p) hx s k

/-- Where an element is the numeral `a`, its successor is the numeral `a + 1`. -/
theorem succRaw_spec {x : NSec.{v, u} K p q h} (hx : NElem q h x) {s : K.P} (k : K.le s q) {a : Nat}
    (A : NRel s (K.trans k h) (K.trans k h) (rs x k) (numRaw.{v, u} a s (K.trans k h))) :
    NRel s (K.trans k h) (K.trans k h) (rs (succRaw x hx) k) (numRaw.{v, u} (a + 1) s (K.trans k h)) :=
  (succRaw_res hx s k).trans ((succRaw_rel _ (numRaw_el.{v, u} a s (K.trans k h)) A).trans (succRaw_num a))

/-- The successors of two related elements of the codes at two stages are related. -/
theorem succRaw_hrel {p' : K.P} {h' : K.le q p'} {x : NSec.{v, u} K p q h} {y : NSec.{v, u} K p' q h'}
    (hx : NElem q h x) (hy : NElem q h' y) (r : NRel q h h' x y) : NRel q h h' (succRaw x hx) (succRaw y hy) :=
  NRel.loc (Loc.mono (fun s k G => G.elim fun a A =>
    (succRaw_spec hx k A).trans ((numRaw_rel.{v, u} (a + 1) s (K.trans k h) (K.trans k h')).trans
      (succRaw_spec hy k ((r.mono s k).symm.trans (A.trans (numRaw_rel.{v, u} a s _ _)))).symm))
    (nat_locally_num q h x hx))

variable (K)

/-- The restriction of an element of the restricted code, as an element of the restriction along the composite, is
related to the reindexed element. -/
theorem resR_nrel {p q s : K.P} (h : K.le q p) (h' : K.le s q) (y : GEl ((gNat.{v, u} K p).res h).code) :
    NRel s h' (K.refl s) (rs y.val h') (resR (modelCoreE.{v, u} K) h h' y).val :=
  ((gResEl_hrel h' y).trans (HRel.coe (modelLevelE.{v, u} K).am
    ((modelCoreE.{v, u} K).resU_trans h h' (gNat.{v, u} K p)) (gResEl h' y).el)).2

/-- The successor of an element of the code. -/
def succEl {q : K.P} (y : GEl (natCode.{v, u} K q)) : GEl (natCode.{v, u} K q) :=
  ⟨succRaw.{v, u} (p := q) (h := K.refl q) y.val y.el, succRaw_el y.el⟩

/-- **The successor of the sheaf model**, at every later stage. -/
def gSucc (p : K.P) : KripkeFunction (modelCoreE.{v, u} K) (gNat.{v, u} K p)
    (constFamily (modelCoreE.{v, u} K) (gNat.{v, u} K p) (gNat.{v, u} K p)) where
  f := fun {_} _ y => succEl.{v, u} K y
  resp := fun {q} _ {y y'} r => (hEqv_iff _ _ _).2
    (succRaw_rel.{v, u} (p := q) (h := K.refl q) (x := y.val) (y := y'.val) y.el y'.el r)
  nat := fun {q s} h h' y => by
    have a2 : NRel s h' (K.refl s) (rs (succEl.{v, u} K (q := q) y).val h')
        (succEl.{v, u} K (q := s) (resR (modelCoreE.{v, u} K) h h' y)).val :=
      (succRaw_res.{v, u} (p := q) (h := K.refl q) y.el s h').trans
        (succRaw_hrel.{v, u} (p := q) (p' := s) (Base.Strict.el_mono (Bs := natB.{v, u} K) y.el s h')
          (resR (modelCoreE.{v, u} K) h h' y).el (resR_nrel K h h' y))
    exact (hEqv_iff _ _ _).2
      ((gResEl_hrel (A := (natCode.{v, u} K p).res h) h' (succEl.{v, u} K (q := q) y)).symm.trans (natHRel a2)).2

end Succ

/-! ## The clauses of the code and of the constructors -/

section Laws

/-- The code of the natural numbers at a later stage is the restriction of the code. -/
theorem gNat_along {p q : K.P} (h : K.le q p) :
    CodeAlong (modelCoreE.{v, u} K) h (gNat.{v, u} K p) (gNat.{v, u} K q) :=
  (codeAlong_iff h _ _).2 (natE q h (K.refl q))

/-- The numeral at a later stage is the restriction of the numeral. -/
theorem gNum_along {p q : K.P} (h : K.le q p) (a : Nat) :
    ElAlong (modelCoreE.{v, u} K) h (A := gNat.{v, u} K p) (A₁ := gNat.{v, u} K q) (gNum.{v, u} K p a)
      (gNum.{v, u} K q a) :=
  (elAlong_iff h (A := gNat.{v, u} K p) (A₁ := gNat.{v, u} K q) _ _).2
    (natHRel (numRaw_rel.{v, u} a q h (K.refl q)))

/-- The successor at a later stage is the restriction of the successor. -/
theorem gSucc_along {p q : K.P} (h : K.le q p) :
    FunctionAlong (modelCoreE.{v, u} K) h (gSucc.{v, u} K p) (gSucc.{v, u} K q) :=
  fun {s} h' y y₁ r =>
    (related_iff (A := (gNat.{v, u} K p).res (K.trans h' h)) (B := (gNat.{v, u} K q).res h') _ _).2
      (natHRel (succRaw_rel.{v, u} (p := s) (h := K.refl s) y.el y₁.el
        ((related_iff (A := (gNat.{v, u} K p).res (K.trans h' h)) (B := (gNat.{v, u} K q).res h') y y₁).1 r).2))

/-- A numeral is related to its cast into the restriction along the identity. -/
theorem atR_num_hrel (p : K.P) (a : Nat) :
    HRel (natU.{v, u} K p) (natU.{v, u} K p) p (K.refl p) (K.refl p) (numRaw.{v, u} a p (K.refl p))
      (atR (modelCoreE.{v, u} K) (A := gNat.{v, u} K p) (gNum.{v, u} K p a)).val :=
  HRel.coe (a := natU.{v, u} K p) (b := natU.{v, u} K p) (modelLevelE.{v, u} K).am
    (natE (p := p) (p' := p) p (K.refl p) (K.refl p)) (gNum.{v, u} K p a).el

/-- The numeral of `a + 1` is the successor of the numeral of `a`. -/
theorem gNum_succ (p : K.P) (a : Nat) :
    Related ((modelCoreE.{v, u} K).S p) (A := gNat.{v, u} K p) (B := (gNat.{v, u} K p).res (K.refl p))
      (gNum.{v, u} K p (a + 1))
      ((gSucc.{v, u} K p).f (K.refl p) (atR (modelCoreE.{v, u} K) (A := gNat.{v, u} K p) (gNum.{v, u} K p a))) :=
  (related_iff (A := gNat.{v, u} K p) (B := (gNat.{v, u} K p).res (K.refl p)) _ _).2
    (natHRel ((succRaw_rel.{v, u} (p := p) (h := K.refl p)
      (atR (modelCoreE.{v, u} K) (A := gNat.{v, u} K p) (gNum.{v, u} K p a)).el
      (numRaw_el.{v, u} a p (K.refl p)) (NRel.symm (atR_num_hrel K p a).2)).trans (succRaw_num a)).symm)

end Laws

/-! ## Transfer of an element along an equality of codes -/

section Transfer

variable {K} {X : Glue.Level.{v, u} K}

/-- An element of a code at a stage, as an element of a code at a later stage that is equal to it there: the cast
of the reindexed element. -/
def GEl.castAlong {p q : K.P} {A : GCode X p} {B : GCode X q} (h : K.le q p)
    (e : Cd.eq A.top.code B.top.code q h (K.refl q)) (x : GEl A) : GEl B :=
  ⟨Cd.coe X.am A.top.ok B.top.ok e (rs x.val h) (Cd.el_mono _ x.el q h),
    Cd.coe_el X.am A.top.ok B.top.ok e (Cd.el_mono _ x.el q h)⟩

omit XE in
theorem GEl.castAlong_hrel {p q : K.P} {A : GCode X p} {B : GCode X q} (h : K.le q p)
    (e : Cd.eq A.top.code B.top.code q h (K.refl q)) (x : GEl A) :
    HRel A.top B.top q h (K.refl q) (rs x.val h) (GEl.castAlong h e x).val :=
  HRel.coe X.am e (Cd.el_mono _ x.el q h)

end Transfer

/-! ## The iteration of the step at a numeral -/

section Iter

variable {K} {p : K.P} {ℓ' : Nat} (M : KripkeFamily (modelCoreE.{v, u} K) (gNat.{v, u} K p) ℓ')

/-- The value of the motive at the numeral `0` of a later stage is the restriction of its value at zero. -/
theorem rec_zero_eq {q : K.P} (h : K.le q p) :
    Cd.eq (M.at (gNum.{v, u} K p 0)).code.top.code (M.fam h (numAt.{v, u} K h 0)).code.top.code q h (K.refl q) :=
  fam_eq M (K.refl p) h h (atR (modelCoreE.{v, u} K) (A := gNat.{v, u} K p) (gNum.{v, u} K p 0))
    (numAt.{v, u} K h 0)
    (((atR_num_hrel K p 0).symm.mono q h).trans (natHRel (numRaw_rel.{v, u} 0 q h (K.refl q))))

/-- The value of the motive at the successor of a numeral is its value at the next numeral. -/
theorem rec_succ_eq {q : K.P} (h : K.le q p) (a : Nat) :
    Cd.eq (M.fam h ((gSucc.{v, u} K p).f h (numAt.{v, u} K h a))).code.top.code
      (M.fam h (numAt.{v, u} K h (a + 1))).code.top.code q (K.refl q) (K.refl q) :=
  M.resp h (x := (gSucc.{v, u} K p).f h (numAt.{v, u} K h a)) (y := numAt.{v, u} K h (a + 1))
    (succRaw_num.{v, u} (p := q) (h := K.refl q) a)

variable (z : GEl (M.at (gNum.{v, u} K p 0)).code) (t : StepSection (modelCoreE.{v, u} K) M (gSucc.{v, u} K p))

/-- **The iteration of the step on the base case**, at the numeral `a` of a later stage: by recursion on `a` in the
metatheory. -/
def recIter {q : K.P} (h : K.le q p) : (a : Nat) → GEl (M.fam h (numAt.{v, u} K h a)).code
  | 0 => GEl.castAlong h (rec_zero_eq M h) z
  | a + 1 => GEl.castAlong (K.refl q) (rec_succ_eq M h a) (t.f h (numAt.{v, u} K h a) (recIter h a))

/-- The numeral at a later stage is the restriction of the numeral. -/
theorem numAt_res {q s : K.P} (h : K.le q p) (h' : K.le s q) (a : Nat) :
    Related ((modelCoreE.{v, u} K).S s) ((modelCoreE.{v, u} K).resEl h' (numAt.{v, u} K h a))
      (numAt.{v, u} K (K.trans h' h) a) :=
  (elAlong_iff h' (A := (gNat.{v, u} K p).res h) (A₁ := (gNat.{v, u} K p).res (K.trans h' h)) _ _).2
    (natHRel (numRaw_rel.{v, u} a s h' (K.refl s)))

/-- **The iteration commutes with restriction.** -/
theorem recIter_coh {q s : K.P} (h : K.le q p) (h' : K.le s q) : ∀ a : Nat,
    HRel (M.fam h (numAt.{v, u} K h a)).code.top (M.fam (K.trans h' h) (numAt.{v, u} K (K.trans h' h) a)).code.top
      s h' (K.refl s) (rs (recIter M z t h a).val h') (recIter M z t (K.trans h' h) a).val
  | 0 => ((GEl.castAlong_hrel h (rec_zero_eq M h) z).symm.mono s h').trans
      (GEl.castAlong_hrel (K.trans h' h) (rec_zero_eq M (K.trans h' h)) z)
  | a + 1 => by
    have c1 := (GEl.castAlong_hrel (K.refl q) (rec_succ_eq M h a)
      (t.f h (numAt.{v, u} K h a) (recIter M z t h a))).symm.mono s h'
    have rm := (elAlong_iff h' (A := M.fam h (numAt.{v, u} K h a))
      (A₁ := M.fam (K.trans h' h) (numAt.{v, u} K (K.trans h' h) a)) _ _).2 (recIter_coh h h' a)
    have c2 := (elAlong_iff h' (A := M.fam h ((gSucc.{v, u} K p).f h (numAt.{v, u} K h a)))
      (A₁ := M.fam (K.trans h' h) ((gSucc.{v, u} K p).f (K.trans h' h) (numAt.{v, u} K (K.trans h' h) a)))
      _ _).1 (t.coh h h' _ _ _ _ (numAt_res h h' a) rm)
    exact c1.trans (c2.trans (GEl.castAlong_hrel (K.refl s) (rec_succ_eq M (K.trans h' h) a) _))

end Iter

/-- **The iterations for two motives, base cases and steps that are restrictions of each other are related.** -/
theorem recIter_along {K : BasePreorder.{v}} [Topology K] [XE : ExtraBase.{v, u} K] {p q : K.P} (h : K.le q p) {ℓ' : Nat}
    {M : KripkeFamily (modelCoreE.{v, u} K) (gNat.{v, u} K p) ℓ'}
    {M₁ : KripkeFamily (modelCoreE.{v, u} K) (gNat.{v, u} K q) ℓ'} {z : GEl (M.at (gNum.{v, u} K p 0)).code}
    {z₁ : GEl (M₁.at (gNum.{v, u} K q 0)).code} {t : StepSection (modelCoreE.{v, u} K) M (gSucc.{v, u} K p)}
    {t₁ : StepSection (modelCoreE.{v, u} K) M₁ (gSucc.{v, u} K q)}
    (hz : ElAlong (modelCoreE.{v, u} K) h (A := M.at (gNum.{v, u} K p 0)) (A₁ := M₁.at (gNum.{v, u} K q 0)) z z₁)
    (ht : StepAlong (modelCoreE.{v, u} K) h t t₁) {s : K.P} (h' : K.le s q) : ∀ a : Nat,
    HRel (M.fam (K.trans h' h) (numAt.{v, u} K (K.trans h' h) a)).code.top
      (M₁.fam h' (numAt.{v, u} K h' a)).code.top s (K.refl s) (K.refl s) (recIter M z t (K.trans h' h) a).val
      (recIter M₁ z₁ t₁ h' a).val
  | 0 => (GEl.castAlong_hrel (K.trans h' h) (rec_zero_eq M (K.trans h' h)) z).symm.trans
      ((((elAlong_iff h (A := M.at (gNum.{v, u} K p 0)) (A₁ := M₁.at (gNum.{v, u} K q 0)) z z₁).1 hz).mono s h').trans
        (GEl.castAlong_hrel h' (rec_zero_eq M₁ h') z₁))
  | a + 1 => by
    have rn : Related ((modelCoreE.{v, u} K).S s) (numAt.{v, u} K (K.trans h' h) a) (numAt.{v, u} K h' a) :=
      (related_iff (A := (gNat.{v, u} K p).res (K.trans h' h)) (B := (gNat.{v, u} K q).res h') _ _).2
        (natHRel (numRaw_rel.{v, u} a s (K.refl s) (K.refl s)))
    have rm := (related_iff (A := M.fam (K.trans h' h) (numAt.{v, u} K (K.trans h' h) a))
      (B := M₁.fam h' (numAt.{v, u} K h' a)) _ _).2 (recIter_along h hz ht h' a)
    have c := (related_iff (A := M.fam (K.trans h' h) ((gSucc.{v, u} K p).f (K.trans h' h)
        (numAt.{v, u} K (K.trans h' h) a)))
      (B := M₁.fam h' ((gSucc.{v, u} K q).f h' (numAt.{v, u} K h' a))) _ _).1 (ht h' _ _ _ _ rn rm)
    exact (GEl.castAlong_hrel (K.refl s) (rec_succ_eq M (K.trans h' h) a) _).symm.trans
      (c.trans (GEl.castAlong_hrel (K.refl s) (rec_succ_eq M₁ h' a) _))

/-! ## The recursor through the sum of the motive -/

section Rec

variable {K} {p : K.P} {ℓ' : Nat} (M : KripkeFamily (modelCoreE.{v, u} K) (gNat.{v, u} K p) ℓ')

/-- The code of the sum `Σ n, M n` at a later stage: the target of the case analysis. -/
abbrev recCd {q : K.P} (h : K.le q p) : Cd (modelLevelE.{v, u} K).Bs q
    (Cd.SgL ((gNat.{v, u} K p).res h).Dom (fun s k x d => (famU (M.sub h) s k x d).L)) :=
  .sigma ((gNat.{v, u} K p).res h).Dom ((gNat.{v, u} K p).res h).code.top.code
    (fun s k x d => (famU (M.sub h) s k x d).code)

theorem recCd_ok {q : K.P} (h : K.le q p) : (recCd M h).Ok :=
  fam_ok (M.sub h)

/-- The sum as a target of the case analysis. -/
def recTgt {q : K.P} (h : K.le q p) :
    LE.Target.{v, u} (Cd.SgL ((gNat.{v, u} K p).res h).Dom (fun s k x d => (famU (M.sub h) s k x d).L)) :=
  Cd.qTarget (modelLevelE.{v, u} K).am (recCd_ok M h)

/-- The value of the motive at a numeral is the code of the family of codes of the sum at its raw element. -/
theorem recFib_eq {q : K.P} (h : K.le q p) (a : Nat) (s : K.P) (k : K.le s q)
    (d : ((gNat.{v, u} K p).res h).Dom s k (numRaw.{v, u} (p := q) a s k)) :
    Cd.eq (M.fam (K.trans k h) (numAt.{v, u} K (K.trans k h) a)).code.top.code
      (famU (M.sub h) s k (numRaw.{v, u} (p := q) a s k) d).code s (K.refl s) (K.refl s) :=
  M.resp (K.trans k h) (x := numAt.{v, u} K (K.trans k h) a)
    (y := GEl.ofRaw ((gNat.{v, u} K p).res h).code k (numRaw.{v, u} (p := q) a s k) d)
    ((natHRel (numRaw_rel.{v, u} a s (K.refl s) k)).trans
      (GEl.ofRaw_hrel ((gNat.{v, u} K p).res h).code k (numRaw.{v, u} (p := q) a s k) d)).2

variable (z : GEl (M.at (gNum.{v, u} K p 0)).code) (t : StepSection (modelCoreE.{v, u} K) M (gSucc.{v, u} K p))

/-- The iteration at a numeral as a raw element of the family of codes of the sum. -/
def recFib {q : K.P} (h : K.le q p) (a : Nat) (s : K.P) (k : K.le s q)
    (d : ((gNat.{v, u} K p).res h).Dom s k (numRaw.{v, u} (p := q) a s k)) :
    Sec.{v, u} (famU (M.sub h) s k (numRaw.{v, u} (p := q) a s k) d).L s (K.refl s) :=
  Cd.coe (modelLevelE.{v, u} K).am (M.fam (K.trans k h) (numAt.{v, u} K (K.trans k h) a)).code.top.ok
    (famU (M.sub h) s k (numRaw.{v, u} (p := q) a s k) d).ok (recFib_eq M h a s k d)
    (recIter M z t (K.trans k h) a).val (recIter M z t (K.trans k h) a).el

theorem recFib_el {q : K.P} (h : K.le q p) (a : Nat) (s : K.P) (k : K.le s q)
    (d : ((gNat.{v, u} K p).res h).Dom s k (numRaw.{v, u} (p := q) a s k)) :
    Cd.el (famU (M.sub h) s k (numRaw.{v, u} (p := q) a s k) d).code s (K.refl s) (recFib M z t h a s k d) :=
  Cd.coe_el (modelLevelE.{v, u} K).am _ _ (recFib_eq M h a s k d) (recIter M z t (K.trans k h) a).el

theorem recFib_hrel {q : K.P} (h : K.le q p) (a : Nat) (s : K.P) (k : K.le s q)
    (d : ((gNat.{v, u} K p).res h).Dom s k (numRaw.{v, u} (p := q) a s k)) :
    HRel (M.fam (K.trans k h) (numAt.{v, u} K (K.trans k h) a)).code.top
      (famU (M.sub h) s k (numRaw.{v, u} (p := q) a s k) d) s (K.refl s) (K.refl s)
      (recIter M z t (K.trans k h) a).val (recFib M z t h a s k d) :=
  HRel.coe (modelLevelE.{v, u} K).am (recFib_eq M h a s k d) (recIter M z t (K.trans k h) a).el

/-- **The branch of the recursor at a value**: the pair of the numeral and of the iteration. -/
def recPair {q : K.P} (h : K.le q p) (a : Nat) (s : K.P) (k : K.le s q) :
    Sec.{v, u} (Cd.SgL ((gNat.{v, u} K p).res h).Dom (fun s k x d => (famU (M.sub h) s k x d).L)) s k :=
  Cd.spair (modelLevelE.{v, u} K).am (recCd_ok M h) (numRaw.{v, u} (p := q) a s k) (numRaw_el.{v, u} a s k)
    (recFib M z t h a s k (Cd.sdom (recCd_ok M h) (numRaw_el.{v, u} a s k)))
    (recFib_el M z t h a s k (Cd.sdom (recCd_ok M h) (numRaw_el.{v, u} a s k)))

theorem recPair_el {q : K.P} (h : K.le q p) (a : Nat) (s : K.P) (k : K.le s q) :
    Cd.el (recCd M h) s k (recPair M z t h a s k) :=
  Cd.spair_el (modelLevelE.{v, u} K).am (recCd_ok M h) (numRaw.{v, u} (p := q) a s k) (numRaw_el.{v, u} a s k)
    (recFib M z t h a s k (Cd.sdom (recCd_ok M h) (numRaw_el.{v, u} a s k)))
    (recFib_el M z t h a s k (Cd.sdom (recCd_ok M h) (numRaw_el.{v, u} a s k)))

/-- The branch at a later stage is the restriction of the branch. -/
theorem recPair_res {q : K.P} (h : K.le q p) (a : Nat) (s : K.P) (k : K.le s q) (w : K.P) (kw : K.le w s) :
    Cd.rel (recCd M h) (recCd M h) w (K.trans kw k) (K.trans kw k) (recPair M z t h a w (K.trans kw k))
      (rs (recPair M z t h a s k) kw) := by
  have o := recCd_ok M h
  have e2 := Cd.spair_res (modelLevelE.{v, u} K).am (recCd_ok M h) (numRaw.{v, u} (p := q) a s k)
    (numRaw_el.{v, u} a s k) (recFib M z t h a s k (Cd.sdom (recCd_ok M h) (numRaw_el.{v, u} a s k)))
    (recFib_el M z t h a s k (Cd.sdom (recCd_ok M h) (numRaw_el.{v, u} a s k))) w kw
  have c3 : HRel (famU (M.sub h) s k (numRaw.{v, u} (p := q) a s k) (Cd.sdom (recCd_ok M h) (numRaw_el.{v, u} a s k)))
      (famU (M.sub h) w (K.trans kw k) (rs (numRaw.{v, u} (p := q) a s k) kw)
        (Cd.sdom (recCd_ok M h) (numRaw_el.{v, u} a w (K.trans kw k)))) w kw (K.refl w)
      (rs (recFib M z t h a s k (Cd.sdom (recCd_ok M h) (numRaw_el.{v, u} a s k))) kw)
      (recPair M z t h a s k w kw).2.2 :=
    ⟨fam_coh (M.sub h) s k _ _ w kw _ _ (numRaw_rel.{v, u} a w (K.trans kw k) (K.trans kw k)),
      Cd.spair_snd (modelLevelE.{v, u} K).am (recCd_ok M h) (numRaw.{v, u} (p := q) a s k) (numRaw_el.{v, u} a s k)
        (recFib M z t h a s k (Cd.sdom (recCd_ok M h) (numRaw_el.{v, u} a s k)))
        (recFib_el M z t h a s k (Cd.sdom (recCd_ok M h) (numRaw_el.{v, u} a s k))) w kw⟩
  have R := ((recFib_hrel M z t h a w (K.trans kw k)
      (Cd.sdom (recCd_ok M h) (numRaw_el.{v, u} a w (K.trans kw k)))).symm.trans
    ((recIter_coh M z t (K.trans k h) kw a).symm.trans
      (((recFib_hrel M z t h a s k (Cd.sdom (recCd_ok M h) (numRaw_el.{v, u} a s k))).mono w kw).trans c3))).2
  exact Cd.rel_trans_self o
    (Cd.spair_rel (modelLevelE.{v, u} K).am (recCd_ok M h) _ _ _ _ _ _ _ _
      (numRaw_rel.{v, u} a w (K.trans kw k) (K.trans kw k)) R)
    (Cd.rel_symm _ _ e2)

/-- **The branches of the recursor.** -/
def recCases {q : K.P} (h : K.le q p) : ConstCases.{v, u} (recTgt M h) XN.{max v u} PUnit.unit where
  f := fun a s k => recPair M z t h a.down s k
  f_el := fun a s k => recPair_el M z t h a.down s k
  f_res := fun a s k w kw => recPair_res M z t h a.down s k w kw

/-- **The recursor into the sum**: the case analysis of the constant sheaf. -/
def recW {q : K.P} (h : K.le q p) (n : GEl ((gNat.{v, u} K p).res h).code) :
    Sec.{v, u} (Cd.SgL ((gNat.{v, u} K p).res h).Dom (fun s k x d => (famU (M.sub h) s k x d).L)) q (K.refl q) :=
  constCase (recCases M z t h) n.val n.el

theorem recW_el {q : K.P} (h : K.le q p) (n : GEl ((gNat.{v, u} K p).res h).code) :
    Cd.el (recCd M h) q (K.refl q) (recW M z t h n) :=
  constCase_el (recCases M z t h) n.el

/-- Where the argument is the numeral `a`, the recursor into the sum is the branch of `a`. -/
theorem recW_spec {q : K.P} (h : K.le q p) (n : GEl ((gNat.{v, u} K p).res h).code) {s : K.P} (k : K.le s q)
    {a : Nat} (A : NRel s k k (rs n.val k) (numRaw.{v, u} (p := q) a s k)) :
    Cd.rel (recCd M h) (recCd M h) s k k (rs (recW M z t h n) k) (recPair M z t h a s k) :=
  Cd.rel_trans_self (recCd_ok M h) (constCase_res (recCases M z t h) n.el s k)
    (Cd.rel_trans_self (recCd_ok M h)
      (constCase_resp (recCases M z t h) (Base.Strict.el_mono (Bs := natB.{v, u} K) n.el s k)
        (numRaw_el.{v, u} a s k) A)
      (constCase_constEl (recCases M z t h) (q := s) (h := k) ⟨a⟩))

/-- **The first projection of the recursor into the sum is related to the argument**: on the cover where the
argument is a numeral. -/
theorem recW_fst {q : K.P} (h : K.le q p) (n : GEl ((gNat.{v, u} K p).res h).code) :
    NRel q (K.refl q) (K.refl q) (Cd.sfst (recW M z t h n)) n.val :=
  NRel.loc (Loc.mono (fun s k G => G.elim fun a A =>
    have r1 : NRel s k k (rs (Cd.sfst (recW M z t h n)) k) (Cd.sfst (rs (recW M z t h n) k)) :=
      Cd.sfst_res (recW_el M z t h n) s k
    have r2 : NRel s k k (Cd.sfst (rs (recW M z t h n) k)) (Cd.sfst (recPair M z t h a s k)) :=
      Cd.sfst_rel (recCd_ok M h) (Cd.el_mono _ (recW_el M z t h n) s k) (recPair_el M z t h a s k)
        (recW_spec M z t h n k A)
    have r3 : NRel s k k (Cd.sfst (recPair M z t h a s k)) (numRaw.{v, u} (p := q) a s k) :=
      numRaw_rel.{v, u} a s k k
    r1.trans (r2.trans (r3.trans A.symm))) (nat_locally_num q (K.refl q) n.val n.el))

/-- The code of the family of codes of the sum at the first projection is the value of the motive at the
argument. -/
theorem recEq {q : K.P} (h : K.le q p) (n : GEl ((gNat.{v, u} K p).res h).code) :
    Cd.eq (famU (M.sub h) q (K.refl q) (Cd.sfst (recW M z t h n)) (Cd.sfst_dom (recW M z t h n))).code
      (M.fam h n).code.top.code q (K.refl q) (K.refl q) :=
  M.resp h (x := GEl.ofRaw ((gNat.{v, u} K p).res h).code (K.refl q) (Cd.sfst (recW M z t h n))
      (Cd.sfst_dom (recW M z t h n))) (y := n)
    ((GEl.ofRaw_hrel ((gNat.{v, u} K p).res h).code (K.refl q) (Cd.sfst (recW M z t h n))
      (Cd.sfst_dom (recW M z t h n))).symm.trans (natHRel (recW_fst M z t h n))).2

/-- **The value of the recursor**: the cast of the second projection of the recursor into the sum. -/
def recVal {q : K.P} (h : K.le q p) (n : GEl ((gNat.{v, u} K p).res h).code) : GEl (M.fam h n).code :=
  ⟨Cd.coe (modelLevelE.{v, u} K).am
      (famU (M.sub h) q (K.refl q) (Cd.sfst (recW M z t h n)) (Cd.sfst_dom (recW M z t h n))).ok
      (M.fam h n).code.top.ok (recEq M z t h n) (Cd.ssnd (recW M z t h n)) (Cd.ssnd_el (recW_el M z t h n)),
    Cd.coe_el (modelLevelE.{v, u} K).am _ _ (recEq M z t h n) (Cd.ssnd_el (recW_el M z t h n))⟩

/-- **Where the argument is the numeral `a`, the recursor is the iteration at `a`.** -/
theorem recVal_spec {q : K.P} (h : K.le q p) (n : GEl ((gNat.{v, u} K p).res h).code) {s : K.P} (k : K.le s q)
    {a : Nat} (A : NRel s k k (rs n.val k) (numRaw.{v, u} (p := q) a s k)) :
    HRel (M.fam h n).code.top (M.fam (K.trans k h) (numAt.{v, u} K (K.trans k h) a)).code.top s k (K.refl s)
      (rs (recVal M z t h n).val k) (recIter M z t (K.trans k h) a).val := by
  have o := recCd_ok M h
  have we := recW_el M z t h n
  have sp := recW_spec M z t h n k A
  have pe := recPair_el M z t h a s k
  have c1 : HRel (M.fam h n).code.top
      (famU (M.sub h) q (K.refl q) (Cd.sfst (recW M z t h n)) (Cd.sfst_dom (recW M z t h n))) s k k
      (rs (recVal M z t h n).val k) (rs (Cd.ssnd (recW M z t h n)) k) :=
    (HRel.coe (modelLevelE.{v, u} K).am (recEq M z t h n) (Cd.ssnd_el we)).symm.mono s k
  have c2 : HRel (famU (M.sub h) q (K.refl q) (Cd.sfst (recW M z t h n)) (Cd.sfst_dom (recW M z t h n)))
      (famU (M.sub h) s k (Cd.sfst (rs (recW M z t h n) k)) (Cd.sfst_dom (rs (recW M z t h n) k))) s k (K.refl s)
      (rs (Cd.ssnd (recW M z t h n)) k) (Cd.ssnd (rs (recW M z t h n) k)) :=
    ⟨fam_coh (M.sub h) q (K.refl q) _ _ s k _ _ (Cd.sfst_res we s k), Cd.ssnd_res we s k⟩
  have c3 : HRel (famU (M.sub h) s k (Cd.sfst (rs (recW M z t h n) k)) (Cd.sfst_dom (rs (recW M z t h n) k)))
      (famU (M.sub h) s k (Cd.sfst (recPair M z t h a s k)) (Cd.sfst_dom (recPair M z t h a s k))) s (K.refl s)
      (K.refl s) (Cd.ssnd (rs (recW M z t h n) k)) (Cd.ssnd (recPair M z t h a s k)) :=
    ⟨fam_eq2 (M.sub h) k k (K.refl s) (K.refl s) _ _ (Cd.sfst_rel o (Cd.el_mono _ we s k) pe sp),
      Cd.ssnd_rel o (Cd.el_mono _ we s k) pe sp⟩
  have c4 : HRel (famU (M.sub h) s k (Cd.sfst (recPair M z t h a s k)) (Cd.sfst_dom (recPair M z t h a s k)))
      (famU (M.sub h) s k (numRaw.{v, u} (p := q) a s k) (Cd.sdom (recCd_ok M h) (numRaw_el.{v, u} a s k))) s
      (K.refl s) (K.refl s) (Cd.ssnd (recPair M z t h a s k))
      (recFib M z t h a s k (Cd.sdom (recCd_ok M h) (numRaw_el.{v, u} a s k))) :=
    ⟨fam_eq2 (M.sub h) k k (K.refl s) (K.refl s) _ _ (numRaw_rel.{v, u} a s k k),
      Cd.ssnd_spair (modelLevelE.{v, u} K).am (recCd_ok M h) (numRaw.{v, u} (p := q) a s k) (numRaw_el.{v, u} a s k)
        (recFib M z t h a s k (Cd.sdom (recCd_ok M h) (numRaw_el.{v, u} a s k)))
        (recFib_el M z t h a s k (Cd.sdom (recCd_ok M h) (numRaw_el.{v, u} a s k)))⟩
  exact c1.trans (c2.trans (c3.trans (c4.trans
    (recFib_hrel M z t h a s k (Cd.sdom (recCd_ok M h) (numRaw_el.{v, u} a s k))).symm)))

/-- **The values of the recursor at two stages, at elements related below, are related.** -/
theorem recVal_hrel {q s : K.P} (h : K.le q p) (h' : K.le s q) (y : GEl ((gNat.{v, u} K p).res h).code)
    (y' : GEl ((gNat.{v, u} K p).res (K.trans h' h)).code) (r : NRel s h' (K.refl s) (rs y.val h') y'.val) :
    HRel (M.fam h y).code.top (M.fam (K.trans h' h) y').code.top s h' (K.refl s) (rs (recVal M z t h y).val h')
      (recVal M z t (K.trans h' h) y').val :=
  HRel.loc (Loc.mono (fun w kw G => G.elim fun a A =>
    (recVal_spec M z t h y (K.trans kw h')
      ((r.mono w kw).trans (A.trans (numRaw_rel.{v, u} a w kw (K.trans kw h'))))).trans
      (recVal_spec M z t (K.trans h' h) y' kw A).symm) (nat_locally_num s (K.refl s) y'.val y'.el))

/-- **The recursor of the natural numbers of the sheaf model.** -/
def recFn : KripkeFunction (modelCoreE.{v, u} K) (gNat.{v, u} K p) M where
  f := fun {_} h n => recVal M z t h n
  resp := fun {q} h {y y'} r => (hEqv_iff _ _ _).2 (recVal_hrel M z t h (K.refl q) y y' r).2
  nat := fun {_ _} h h' y => (hEqv_iff _ _ _).2
    ((gResEl_hrel h' (recVal M z t h y)).symm.trans
      (recVal_hrel M z t h h' y (resR (modelCoreE.{v, u} K) h h' y) (resR_nrel K h h' y))).2

end Rec

/-! ## The equations of the recursor -/

section Eqns

variable {K} {p : K.P} {ℓ' : Nat} (M : KripkeFamily (modelCoreE.{v, u} K) (gNat.{v, u} K p) ℓ')
  (z : GEl (M.at (gNum.{v, u} K p 0)).code) (t : StepSection (modelCoreE.{v, u} K) M (gSucc.{v, u} K p))

/-- **The recursor at zero is the base case.** -/
theorem recFn_zero {q : K.P} (h : K.le q p) :
    Related ((modelCoreE.{v, u} K).S q)
      (A := M.fam h ((modelCoreE.{v, u} K).resEl h (A := gNat.{v, u} K p) (gNum.{v, u} K p 0)))
      (B := (M.at (gNum.{v, u} K p 0)).res h)
      ((recFn M z t).f h ((modelCoreE.{v, u} K).resEl h (A := gNat.{v, u} K p) (gNum.{v, u} K p 0)))
      ((modelCoreE.{v, u} K).resEl h (A := M.at (gNum.{v, u} K p 0)) z) := by
  have A0 : NRel q (K.refl q) (K.refl q) (gResEl h (gNum.{v, u} K p 0)).val (numRaw.{v, u} 0 q (K.refl q)) :=
    ((gResEl_hrel h (gNum.{v, u} K p 0)).symm.trans (natHRel (numRaw_rel.{v, u} 0 q h (K.refl q)))).2
  exact (related_iff (A := M.fam h ((modelCoreE.{v, u} K).resEl h (A := gNat.{v, u} K p) (gNum.{v, u} K p 0)))
    (B := (M.at (gNum.{v, u} K p 0)).res h) _ _).2
    ((recVal_spec M z t h (gResEl h (gNum.{v, u} K p 0)) (K.refl q) A0).trans
      ((GEl.castAlong_hrel h (rec_zero_eq M h) z).symm.trans (gResEl_hrel h z)))

/-- **The recursor at a successor is the step at the recursor**: on the cover where the argument is a numeral, by
the coherence of the step. -/
theorem recFn_succ {q : K.P} (h : K.le q p) (n : GEl ((gNat.{v, u} K p).res h).code) :
    ((modelCoreE.{v, u} K).S q).Eqv (M.fam h ((gSucc.{v, u} K p).f h n))
      ((recFn M z t).f h ((gSucc.{v, u} K p).f h n)) (t.f h n ((recFn M z t).f h n)) := by
  have H : HRel (M.fam h ((gSucc.{v, u} K p).f h n)).code.top (M.fam h ((gSucc.{v, u} K p).f h n)).code.top q
      (K.refl q) (K.refl q) (recVal M z t h ((gSucc.{v, u} K p).f h n)).val (t.f h n (recVal M z t h n)).val := by
    refine HRel.loc (Loc.mono (fun s k G => G.elim fun a A => ?_) (nat_locally_num q (K.refl q) n.val n.el))
    have L := recVal_spec M z t h ((gSucc.{v, u} K p).f h n) k (a := a + 1)
      (succRaw_spec.{v, u} (p := q) (h := K.refl q) n.el k A)
    have c := (GEl.castAlong_hrel (K.refl s) (rec_succ_eq M (K.trans k h) a)
      (t.f (K.trans k h) (numAt.{v, u} K (K.trans k h) a) (recIter M z t (K.trans k h) a))).symm
    have R1 : Related ((modelCoreE.{v, u} K).S s) ((modelCoreE.{v, u} K).resEl k n)
        (numAt.{v, u} K (K.trans k h) a) :=
      (elAlong_iff k (A := (gNat.{v, u} K p).res h) (A₁ := (gNat.{v, u} K p).res (K.trans k h)) _ _).2
        (natHRel (A.trans (numRaw_rel.{v, u} a s k (K.refl s))))
    have R2 := (elAlong_iff k (A := M.fam h n) (A₁ := M.fam (K.trans k h) (numAt.{v, u} K (K.trans k h) a))
      _ _).2 (recVal_spec M z t h n k A)
    have d := (elAlong_iff k (A := M.fam h ((gSucc.{v, u} K p).f h n))
      (A₁ := M.fam (K.trans k h) ((gSucc.{v, u} K p).f (K.trans k h) (numAt.{v, u} K (K.trans k h) a)))
      _ _).1 (t.coh h k n (recVal M z t h n) _ _ R1 R2)
    exact L.trans (c.trans d.symm)
  exact H.2

end Eqns

/-- **The recursors for two motives, base cases and steps that are restrictions of each other are restrictions of
each other.** The hypothesis on the motives is not used: the equality of their values follows from the relations
of the base cases and of the steps. -/
theorem recFn_along {K : BasePreorder.{v}} [Topology K] [XE : ExtraBase.{v, u} K] {p q : K.P} (h : K.le q p) {ℓ' : Nat}
    {M : KripkeFamily (modelCoreE.{v, u} K) (gNat.{v, u} K p) ℓ'}
    {M₁ : KripkeFamily (modelCoreE.{v, u} K) (gNat.{v, u} K q) ℓ'} {z : GEl (M.at (gNum.{v, u} K p 0)).code}
    {z₁ : GEl (M₁.at (gNum.{v, u} K q 0)).code} {t : StepSection (modelCoreE.{v, u} K) M (gSucc.{v, u} K p)}
    {t₁ : StepSection (modelCoreE.{v, u} K) M₁ (gSucc.{v, u} K q)}
    (hz : ElAlong (modelCoreE.{v, u} K) h (A := M.at (gNum.{v, u} K p 0)) (A₁ := M₁.at (gNum.{v, u} K q 0)) z z₁)
    (ht : StepAlong (modelCoreE.{v, u} K) h t t₁) :
    FunctionAlong (modelCoreE.{v, u} K) h (recFn M z t) (recFn M₁ z₁ t₁) :=
  fun {s} h' y y₁ r => by
    have ry : NRel s (K.refl s) (K.refl s) y.val y₁.val :=
      ((related_iff (A := (gNat.{v, u} K p).res (K.trans h' h)) (B := (gNat.{v, u} K q).res h') y y₁).1 r).2
    refine (related_iff (A := M.fam (K.trans h' h) y) (B := M₁.fam h' y₁) _ _).2 (HRel.loc (Loc.mono
      (fun w kw G => G.elim fun a A => ?_) (nat_locally_num s (K.refl s) y₁.val y₁.el)))
    exact (recVal_spec M z t (K.trans h' h) y kw ((ry.mono w kw).trans A)).trans
      ((recIter_along h hz ht (K.trans kw h') a).trans (recVal_spec M₁ z₁ t₁ h' y₁ kw A).symm)

end NatModel

open NatModel

/-! ## The structure -/

/-- **The natural numbers of the sheaf model**, with the recursor into every level. Related numerals of different
value exist exactly where the empty sieve covers, so `Goal` is a proposition that holds at such stages. -/
def glueFullNatE (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) : FullNat Goal (modelCoreE.{v, u} K) where
  natC := gNat.{v, u} K
  zero := fun p => gNum.{v, u} K p 0
  succ := gSucc.{v, u} K
  nat_along := fun h => gNat_along K h
  zero_along := fun h => gNum_along K h 0
  succ_along := fun h => gSucc_along K h
  natRec := fun M z t => recFn M z t
  natRec_zero := @fun _ _ M z t _ h => recFn_zero M z t h
  natRec_succ := @fun _ _ M z t _ h n => recFn_succ M z t h n
  natRec_along := @fun _ _ h _ _ _ _ _ _ _ _ hz ht => recFn_along h hz ht
  num := gNum.{v, u} K
  num_zero := fun p => Cd.el_rel _ (gNum.{v, u} K p 0).el
  num_succ := fun p a => gNum_succ K p a
  num_inj := fun p a b r f => gNum_inj K Goal hG p a b r f

omit XE in
/-- **The natural numbers of the sheaf model with one universe**: `glueFullNatE` with the family with one code as
the further base codes. -/
def glueFullNat (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) : FullNat Goal (modelCore.{v, u} K) :=
  glueFullNatE.{v, u} (XE := ExtraBase.single.{v, u} K) K Goal hG

end SheafModel
