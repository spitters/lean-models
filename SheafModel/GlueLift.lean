/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueBasic

/-!
# The codes of a level of the sheaf model as codes of the level above

Let `Y := modelLevelE K` be a level of the sheaf model over a preorder `K` with a topology, with further base codes
`XE`. The level above, `nextLevel K`, has as further base codes the universe of sheaves of `Y` and the codes of that
universe (`nextExtra`, from `Sheaf.Glue.Base.next`). This file gives the data of the structure `StepBase` of
`SheafModel/StepBase.lean` for the cores `glueCore Y` (below) and `nextCore K` (above), on the raw level:

* `liftCode`, `liftU`: a code of `Y` as the section of base codes `NT.el` of its members, with the same equality
  (`liftU_eq`); restriction is reindexing on both sides (`liftU_res`).
* `liftDownEl`, `liftUpEl`: a raw element of `NT.el c` is `ULift` of a raw element of `c`, with the same relation
  (`liftDownEl_rel`, `liftDownEl_up`, `liftDownEl_res`).
* `prpDown`, `prpUp`: the codes of level `0` of both cores are the closed sieves (`prpDown_eq`, `prpDown_res`,
  `prpDown_up`, `prpDownEl`, `prpDownEl'`).
* `uniU`: the section of the base code `NT.univ`. An element of it is a section of codes of `Y` that is coherent at
  every stage, which is a code of `glueCore Y` (`uniIn`, `uniOut`); two elements are related exactly when their codes
  at the stage are equal (`uni_eqv`), and related elements along a restriction have codes that are equal along it
  (`uniOut_along`).
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue

variable (K : BasePreorder.{v}) [Topology K] [XE : ExtraBase.{v, u} K]

/-- The further base codes of the level above: the universe of sheaves of the level and its codes. -/
@[instance_reducible]
def nextExtra : ExtraBase.{v, max v u + 1} K where
  E := Base.next (modelBase.{v, u} K)
  am := (modelAmalg.{v, u} K).next

/-- The level above the level of the sheaf model. -/
abbrev nextLevel : Glue.Level.{v, max v u + 1} K :=
  modelLevelE.{v, max v u + 1} (XE := nextExtra.{v, u} K) K

/-- The Kripke core of the level above. -/
abbrev nextCore : KripkeCore.{v, max v (max v u + 1) + 1} K :=
  glueCore (nextLevel.{v, u} K)

/-- The universe of the core of the level above is one above the universe of the core of the level. -/
example : KripkeCore.{v, (max v u + 1) + 1} K := nextCore.{v, u} K

/-- A base code of the next level of the base family of the level, as a base code of the level above. -/
abbrev nextT {p : K.P} (t : NT (modelBase.{v, u} K) p) : (nextLevel.{v, u} K).Bs.T p :=
  Sum.inr (Sum.inr (Sum.inr t))

variable {K}

/-! ## Codes -/

section Codes

variable {p : K.P}

/-- The code of the level above of a code of the universe of the level: the base code `NT.el`. -/
def liftUCode (c : UCode (modelBase.{v, u} K) p) : UCode (nextLevel.{v, u} K).Bs p :=
  ⟨_, Cd.base (nextT.{v, u} K (NT.el c)), fun q h => Cd.ok_refl c.code c.ok q h⟩

/-- Two codes of the level above of two codes are equal exactly when the codes are. -/
theorem eq_liftUCode {p' q : K.P} (c : UCode (modelBase.{v, u} K) p) (c' : UCode (modelBase.{v, u} K) p')
    (h : K.le q p) (h' : K.le q p') :
    Cd.eq (liftUCode c).code (liftUCode c').code q h h' ↔ Cd.eq c.code c'.code q h h' :=
  Iff.rfl

/-- Two raw elements of the codes of the level above of two codes are related exactly when their values are. -/
theorem rel_liftUCode {p' q : K.P} (c : UCode (modelBase.{v, u} K) p) (c' : UCode (modelBase.{v, u} K) p')
    (h : K.le q p) (h' : K.le q p') (x : Sec.{v, max v u + 1} (liftUCode c).L q h)
    (y : Sec.{v, max v u + 1} (liftUCode c').L q h') :
    Cd.rel (liftUCode c).code (liftUCode c').code q h h' x y ↔
      Cd.rel c.code c'.code q h h' (fun s k => (x s k).down) (fun s k => (y s k).down) :=
  Iff.rfl

/-- A raw element of the code of the level above of a code is an element exactly when its value is. -/
theorem el_liftUCode {q : K.P} (c : UCode (modelBase.{v, u} K) p) (h : K.le q p)
    (x : Sec.{v, max v u + 1} (liftUCode c).L q h) :
    Cd.el (liftUCode c).code q h x ↔ Cd.el c.code q h (fun s k => (x s k).down) :=
  Iff.rfl

/-- `HRel` of the codes of the level above is `HRel` of the codes, on the values. -/
theorem hrel_liftUCode {p' q : K.P} (c : UCode (modelBase.{v, u} K) p) (c' : UCode (modelBase.{v, u} K) p')
    (h : K.le q p) (h' : K.le q p') (x : Sec.{v, max v u + 1} (liftUCode c).L q h)
    (y : Sec.{v, max v u + 1} (liftUCode c').L q h') :
    HRel (liftUCode c) (liftUCode c') q h h' x y ↔
      HRel c c' q h h' (fun s k => (x s k).down) (fun s k => (y s k).down) :=
  Iff.rfl

/-- **The code of the level above of a code of the level**: the section of the base codes of its members. -/
def liftCode (A : GCode (modelLevelE.{v, u} K) p) : GCode (nextLevel.{v, u} K) p where
  sec := fun s k => liftUCode (A.sec s k)
  coh := fun s k t kt => A.coh s k t kt

/-- **The code of the level above of a code of a positive level.** -/
def liftU {ℓ : Nat} (A : GU (modelLevelE.{v, u} K) p (ℓ + 1)) : GU (nextLevel.{v, u} K) p (ℓ + 1) :=
  GU.ofCode (Nat.succ_le_succ (Nat.zero_le ℓ)) (liftCode A.code)

/-- **Two codes of the level above of two codes are equal exactly when the codes are.** -/
theorem liftU_eq {ℓ : Nat} (A B : GU (modelLevelE.{v, u} K) p (ℓ + 1)) :
    (glueSetoid (nextLevel.{v, u} K) p).CodeEq (liftU A) (liftU B) ↔
      (glueSetoid (modelLevelE.{v, u} K) p).CodeEq A B :=
  Iff.rfl

/-- **The restriction of the code of the level above is the code of the level above of the restriction**: both are
reindexings. -/
theorem liftU_res {q : K.P} (h : K.le q p) {ℓ : Nat} (A : GU (modelLevelE.{v, u} K) p (ℓ + 1)) :
    (glueSetoid (nextLevel.{v, u} K) q).CodeEq ((nextCore.{v, u} K).resU h (liftU A))
      (liftU ((glueCore (modelLevelE.{v, u} K)).resU h A)) :=
  Cd.ok_refl _ (A.code.sec q h).ok _ _

end Codes

/-! ## Elements -/

section Elements

variable {p : K.P} {ℓ : Nat}

/-- **The element of the code of an element of its code of the level above**: the values. -/
def liftDownEl {A : GU (modelLevelE.{v, u} K) p (ℓ + 1)} (x : ((nextCore.{v, u} K).S p).El (liftU A)) :
    ((glueCore (modelLevelE.{v, u} K)).S p).El A where
  val := fun s k => (x.val s k).down
  el := x.el

/-- **The element of the code of the level above of an element of the code.** -/
def liftUpEl {A : GU (modelLevelE.{v, u} K) p (ℓ + 1)} (y : ((glueCore (modelLevelE.{v, u} K)).S p).El A) :
    ((nextCore.{v, u} K).S p).El (liftU A) where
  val := fun s k => ⟨y.val s k⟩
  el := y.el

/-- **Two elements of two codes of the level above are related exactly when their elements of the codes are.** -/
theorem liftDownEl_rel {A B : GU (modelLevelE.{v, u} K) p (ℓ + 1)} (x : ((nextCore.{v, u} K).S p).El (liftU A))
    (y : ((nextCore.{v, u} K).S p).El (liftU B)) :
    Related ((glueCore (modelLevelE.{v, u} K)).S p) (liftDownEl x) (liftDownEl y) ↔
      Related ((nextCore.{v, u} K).S p) x y :=
  (related_iff (A := A) (B := B) (liftDownEl x) (liftDownEl y)).trans
    (related_iff (A := liftU A) (B := liftU B) x y).symm

theorem liftDownEl_up {A : GU (modelLevelE.{v, u} K) p (ℓ + 1)}
    (y : ((glueCore (modelLevelE.{v, u} K)).S p).El A) :
    ((glueCore (modelLevelE.{v, u} K)).S p).Eqv A (liftDownEl (liftUpEl y)) y :=
  Cd.el_rel _ y.el

theorem liftUpEl_down {A : GU (modelLevelE.{v, u} K) p (ℓ + 1)} (x : ((nextCore.{v, u} K).S p).El (liftU A)) :
    ((nextCore.{v, u} K).S p).Eqv (liftU A) (liftUpEl (liftDownEl x)) x :=
  Cd.el_rel _ x.el

/-- **The element of the code of a restriction is the restriction of the element of the code.** -/
theorem liftDownEl_res {q : K.P} (h : K.le q p) {A : GU (modelLevelE.{v, u} K) p (ℓ + 1)}
    (x : ((nextCore.{v, u} K).S p).El (liftU A)) :
    Related ((glueCore (modelLevelE.{v, u} K)).S q)
      (liftDownEl (((nextCore.{v, u} K).S q).cast (liftU_res h A) ((nextCore.{v, u} K).resEl h x)))
      ((glueCore (modelLevelE.{v, u} K)).resEl h (liftDownEl x)) := by
  refine Related.trans ?_ (Related.of_eqv (liftDownEl_up ((glueCore (modelLevelE.{v, u} K)).resEl h (liftDownEl x))))
  refine (liftDownEl_rel _ _).2 ?_
  refine Related.trans (Related.symm (Related.cast (liftU_res h A) ((nextCore.{v, u} K).resEl h x))) ?_
  refine (related_iff (A := (liftU A).res h) (B := liftU (A.res h)) _ _).2 ?_
  exact (gResEl_hrel h x).symm.trans (gResEl_hrel h (liftDownEl x))

end Elements

/-! ## Propositions -/

section Props

variable {p : K.P}

/-- **The proposition of the level of a proposition of the level above**: the same closed sieve. -/
def prpDown (A : GU (nextLevel.{v, u} K) p 0) : GU (modelLevelE.{v, u} K) p 0 :=
  GU.ofProp ⟨A.prop.P, A.prop.mono, A.prop.closed⟩

/-- **The proposition of the level above of a proposition of the level**: the same closed sieve. -/
def prpUp (X : GU (modelLevelE.{v, u} K) p 0) : GU (nextLevel.{v, u} K) p 0 :=
  GU.ofProp ⟨X.prop.P, X.prop.mono, X.prop.closed⟩

/-- The proposition of the level holds at the stages at which the proposition of the level above holds. -/
theorem prpDown_holds (A : GU (nextLevel.{v, u} K) p 0) (q : K.P) (h : K.le q p) :
    (prpDown A).Holds q h ↔ A.Holds q h :=
  Iff.rfl

theorem prpUp_holds (X : GU (modelLevelE.{v, u} K) p 0) (q : K.P) (h : K.le q p) :
    (prpUp X).Holds q h ↔ X.Holds q h :=
  Iff.rfl

/-- **Two propositions of the level above are equal exactly when their propositions of the level are**: both say
that the two sieves agree on a cover. -/
theorem prpDown_eq (A A' : GU (nextLevel.{v, u} K) p 0) :
    (glueSetoid (nextLevel.{v, u} K) p).CodeEq A A' ↔
      (glueSetoid (modelLevelE.{v, u} K) p).CodeEq (prpDown A) (prpDown A') :=
  (GU.eq_iff_holds A A' p (K.refl p) (K.refl p)).trans
    (GU.eq_iff_holds (prpDown A) (prpDown A') p (K.refl p) (K.refl p)).symm

theorem prpDown_res {q : K.P} (h : K.le q p) (A : GU (nextLevel.{v, u} K) p 0) :
    (glueSetoid (modelLevelE.{v, u} K) q).CodeEq (prpDown ((nextCore.{v, u} K).resU h A))
      ((glueCore (modelLevelE.{v, u} K)).resU h (prpDown A)) :=
  GU.codeEq_of_iff (X := modelLevelE.{v, u} K) (prpDown (A.res h)) ((prpDown A).res h) fun _ _ => Iff.rfl

theorem prpDown_up (X : GU (modelLevelE.{v, u} K) p 0) :
    (glueSetoid (modelLevelE.{v, u} K) p).CodeEq (prpDown (prpUp X)) X :=
  GU.codeEq_of_iff (prpDown (prpUp X)) X fun _ _ => Iff.rfl

theorem prpUp_down (A : GU (nextLevel.{v, u} K) p 0) :
    (glueSetoid (nextLevel.{v, u} K) p).CodeEq (prpUp (prpDown A)) A :=
  GU.codeEq_of_iff (prpUp (prpDown A)) A fun _ _ => Iff.rfl

/-- **The proof of the proposition of the level of a proof of a proposition of the level above.** -/
def prpDownEl {A : GU (nextLevel.{v, u} K) p 0} (x : ((nextCore.{v, u} K).S p).El A) :
    ((glueCore (modelLevelE.{v, u} K)).S p).El (prpDown A) :=
  (prpDown A).proof (A.holds_of_el x)

/-- **The proof of a proposition of the level above of a proof of its proposition of the level.** -/
def prpDownEl' {A : GU (nextLevel.{v, u} K) p 0} (y : ((glueCore (modelLevelE.{v, u} K)).S p).El (prpDown A)) :
    ((nextCore.{v, u} K).S p).El A :=
  A.proof ((prpDown A).holds_of_el y)

end Props

/-! ## The universe -/

section Universe

omit XE in
/-- Two coherent sections of codes at two stages that are related, as elements of the universe, at a stage below
both, have equal codes at their stages there: the equality of codes has local character. -/
theorem eq_of_UR {Bs : Base.{v, u} K} [Base.Strict Bs] {p p' r : K.P} (x : USec Bs p) (y : USec Bs p')
    (cx : ∀ s (k : K.le s p), Cd.eq (x p (K.refl p)).code (x s k).code s k (K.refl s))
    (cy : ∀ s (k : K.le s p'), Cd.eq (y p' (K.refl p')).code (y s k).code s k (K.refl s))
    (h : K.le r p) (h' : K.le r p')
    (R : UR r (fun s k => x s (K.trans k h)) (fun s k => y s (K.trans k h'))) :
    Cd.eq (x p (K.refl p)).code (y p' (K.refl p')).code r h h' :=
  Cd.eq_loc _ _ r h h' (Loc.mono (fun s k H =>
    Cd.eq_trans _ _ _ (cx s (K.trans k h))
      (Cd.eq_trans _ _ _ (H s (K.refl s)).1 (Cd.eq_symm _ _ (cy s (K.trans k h'))))) R)

omit XE in
/-- Two coherent sections of codes at a stage whose codes at the stage are equal are related as elements of the
universe. -/
theorem UR_of_eq {Bs : Base.{v, u} K} [Base.Strict Bs] {p : K.P} (x y : USec Bs p)
    (cx : ∀ s (k : K.le s p) t (kt : K.le t s), Cd.eq (x s k).code (x t (K.trans kt k)).code t kt (K.refl t))
    (cy : ∀ s (k : K.le s p) t (kt : K.le t s), Cd.eq (y s k).code (y t (K.trans kt k)).code t kt (K.refl t))
    (E : Cd.eq (x p (K.refl p)).code (y p (K.refl p)).code p (K.refl p) (K.refl p)) : UR p x y :=
  Loc.unit fun s k t kt =>
    have E' : Cd.eq (x t (K.trans kt k)).code (y t (K.trans kt k)).code t (K.refl t) (K.refl t) :=
      Cd.eq_trans _ _ _ (Cd.eq_symm _ _ (cx p (K.refl p) t (K.trans kt k)))
        (Cd.eq_trans _ _ _ (Cd.eq_mono _ _ p _ _ E t (K.trans kt k)) (cy p (K.refl p) t (K.trans kt k)))
    ⟨Cd.eq_trans _ _ _ (cx s k t kt) E', Cd.eq_trans _ _ _ E' (Cd.eq_symm _ _ (cy s k t kt))⟩

variable (K) in
/-- The section of the base code of the universe of sheaves of the level. -/
def uniCode (p : K.P) : GCode (nextLevel.{v, u} K) p where
  sec := fun s _ => ⟨_, Cd.base (nextT.{v, u} K (p := s) NT.univ), fun _ _ => True.intro⟩
  coh := fun _ _ _ _ => True.intro

variable (K) in
/-- **The universe of sheaves of the level**, a code of every positive level of the level above. -/
def uniU (m : Nat) (p : K.P) : GU (nextLevel.{v, u} K) p (m + 1) :=
  GU.ofCode (Nat.succ_le_succ (Nat.zero_le m)) (uniCode.{v, u} K p)

variable {p : K.P} {m : Nat}

/-- **A code of a positive level, as an element of the universe**: its section. -/
def uniIn (X : GU (modelLevelE.{v, u} K) p (m + 1)) : ((nextCore.{v, u} K).S p).El (uniU.{v, u} K (m + 1) p) where
  val := X.code.sec
  el := X.code.coh

/-- **The code of an element of the universe**: the raw element is a section of codes, and the predicate of the
elements of the universe is the coherence of the section at every stage. -/
def uniOut (x : ((nextCore.{v, u} K).S p).El (uniU.{v, u} K (m + 1) p)) : GU (modelLevelE.{v, u} K) p (m + 1) :=
  GU.ofCode (Nat.succ_le_succ (Nat.zero_le m)) ⟨x.val, x.el⟩

theorem uniOut_in (X : GU (modelLevelE.{v, u} K) p (m + 1)) :
    (glueSetoid (modelLevelE.{v, u} K) p).CodeEq (uniOut (uniIn X)) X :=
  Cd.ok_refl _ X.code.top.ok _ _

theorem uniIn_out (x : ((nextCore.{v, u} K).S p).El (uniU.{v, u} K (m + 1) p)) :
    ((nextCore.{v, u} K).S p).Eqv (uniU.{v, u} K (m + 1) p) (uniIn (uniOut x)) x :=
  Cd.el_rel _ x.el

/-- **Two elements of the universe are related exactly when their codes are equal at the stage.** The relation of
the universe says that the members of the two sections are equal on a cover; the sections are coherent, and the
equality of codes has local character. -/
theorem uni_eqv (x y : ((nextCore.{v, u} K).S p).El (uniU.{v, u} K (m + 1) p)) :
    ((nextCore.{v, u} K).S p).Eqv (uniU.{v, u} K (m + 1) p) x y ↔
      (glueSetoid (modelLevelE.{v, u} K) p).CodeEq (uniOut x) (uniOut y) :=
  ⟨fun R => eq_of_UR x.val y.val (x.el p (K.refl p)) (y.el p (K.refl p)) (K.refl p) (K.refl p) R,
    fun E => UR_of_eq x.val y.val x.el y.el E⟩

/-- **The universe at a later stage is the restriction of the universe.** -/
theorem uni_along {q : K.P} (h : K.le q p) :
    CodeAlong (nextCore.{v, u} K) h (uniU.{v, u} K (m + 1) p) (uniU.{v, u} K (m + 1) q) :=
  (codeAlong_iff h _ _).2 True.intro

/-- **The codes of two elements of the universe that are related along a restriction are equal along it.** -/
theorem uniOut_along {q : K.P} (h : K.le q p) (a : ((nextCore.{v, u} K).S p).El (uniU.{v, u} K (m + 1) p))
    (a₁ : ((nextCore.{v, u} K).S q).El (uniU.{v, u} K (m + 1) q)) (r : ElAlong (nextCore.{v, u} K) h a a₁) :
    CodeAlong (glueCore (modelLevelE.{v, u} K)) h (uniOut a) (uniOut a₁) :=
  (codeAlong_iff h (uniOut a) (uniOut a₁)).2
    (eq_of_UR a.val a₁.val (a.el p (K.refl p)) (a₁.el q (K.refl q)) h (K.refl q)
      ((elAlong_iff h (A := uniU.{v, u} K (m + 1) p) (A₁ := uniU.{v, u} K (m + 1) q) a a₁).1 r).2)

end Universe

end SheafModel
