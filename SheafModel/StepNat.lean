/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.StepIso
import SheafModel.TowerCore

/-!
# The natural numbers of a code isomorphic to the natural numbers

Let `N` be the natural numbers of a core `C`. A code at every stage that is isomorphic to `N.natC`, by isomorphisms
that restrict to each other, has zero, successor, numerals and a recursor into every level: those of `N`, carried
along the isomorphism.

* `KIso.invAt`: the value of the inverse of an isomorphism at an element of the stage itself;
* `StepSection.related`: the step of a recursion respects the relation;
* `NatIso Goal N`: a code of `C` at every stage with such isomorphisms, and `NatIso.full : FullNat Goal C`, the
  natural numbers on that code;
* `NatCmp Goal N D`: the same for a code of the core `D.core` of named codes, and
  `NatCmp.full : FullNat Goal D.core`;
* `NatCmp.full_num`: the isomorphism sends the numerals to the numerals.
-/

set_option autoImplicit false

universe v w

namespace SheafModel

open Sheaf Tower

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K}

/-! ## The inverse of an isomorphism at the stage itself -/

namespace KIso

variable {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A' : (C.S p).U ℓ'}

/-- Related elements are related as elements of the restriction along the identity. -/
theorem atR_rel {p : K.P} {ℓ : Nat} {A A' : (C.S p).U ℓ} {y : (C.S p).El A} {y' : (C.S p).El A'}
    (r : Related (C.S p) y y') : Related (C.S p) (atR C y) (atR C y') :=
  Related.trans (Related.symm (atR_related y)) (Related.trans r (atR_related y'))

/-- The value of the inverse at an element of the stage itself. -/
def invAt (i : KIso C A A') (y : (C.S p).El A') : (C.S p).El A :=
  (C.S p).cast (C.resU_refl A) (i.inv.f (K.refl p) (atR C y))

theorem invAt_related (i : KIso C A A') (y : (C.S p).El A') :
    Related (C.S p) (i.invAt y) (i.inv.f (K.refl p) (atR C y)) :=
  Related.symm (Related.cast (C.resU_refl A) (i.inv.f (K.refl p) (atR C y)))

/-- The element of the restriction along the identity of a value of the inverse. -/
theorem atR_invAt (i : KIso C A A') (y : (C.S p).El A') :
    Related (C.S p) (atR C (i.invAt y)) (i.inv.f (K.refl p) (atR C y)) :=
  Related.trans (Related.symm (atR_related (i.invAt y))) (i.invAt_related y)

theorem invAt_congr (i : KIso C A A') {y y' : (C.S p).El A'} (r : Related (C.S p) y y') :
    Related (C.S p) (i.invAt y) (i.invAt y') :=
  Related.trans (i.invAt_related y)
    (Related.trans (fun_related i.inv (K.refl p) (atR_rel r)) (Related.symm (i.invAt_related y')))

/-- The isomorphism at the value of its inverse. -/
theorem to_invAt (i : KIso C A A') (y : (C.S p).El A') :
    Related (C.S p) (i.to.f (K.refl p) (atR C (i.invAt y))) y :=
  Related.trans (fun_related i.to (K.refl p) (i.atR_invAt y))
    (Related.trans (i.to_inv (K.refl p) (atR C y)) (Related.symm (atR_related y)))

theorem invAt_inj (i : KIso C A A') {y y' : (C.S p).El A'} (r : Related (C.S p) (i.invAt y) (i.invAt y')) :
    Related (C.S p) y y' :=
  Related.trans (Related.symm (i.to_invAt y))
    (Related.trans (fun_related i.to (K.refl p) (atR_rel r)) (i.to_invAt y'))

/-- The restriction of a value of the inverse is the value of the inverse at every element related to the
restriction. -/
theorem invAt_res (i : KIso C A A') {q : K.P} (h : K.le q p) (y : (C.S p).El A')
    (y' : (C.S q).El (C.resU h A')) (r : Related (C.S q) (C.resEl h y) y') :
    Related (C.S q) (C.resEl h (i.invAt y)) (i.inv.f h y') :=
  Related.trans (C.resEl_related h (i.invAt_related y))
    (fun_res_related i.inv (K.refl p) h (atR C y) y'
      (Related.trans (C.resEl_related h (Related.symm (atR_related y))) r))

/-- The isomorphism at the restriction of a value of its inverse. -/
theorem to_res_invAt (i : KIso C A A') {q : K.P} (h : K.le q p) (y : (C.S p).El A') :
    Related (C.S q) (i.to.f h (C.resEl h (i.invAt y))) (C.resEl h y) :=
  Related.trans (fun_related i.to h (i.invAt_res h y (C.resEl h y) (Related.refl _)))
    (i.to_inv h (C.resEl h y))

/-- The values of the inverses of isomorphisms that restrict to each other restrict to each other. -/
theorem invAt_along {q : K.P} {h : K.le q p} {A₁ : (C.S q).U ℓ} {A₁' : (C.S q).U ℓ'} {i : KIso C A A'}
    {i₁ : KIso C A₁ A₁'} (a : Along h i i₁) {y : (C.S p).El A'} {y₁ : (C.S q).El A₁'}
    (r : Related (C.S q) (C.resEl h y) y₁) : Related (C.S q) (C.resEl h (i.invAt y)) (i₁.invAt y₁) :=
  Related.trans (i.invAt_res h y (C.resEl h y) (Related.refl _))
    (Related.trans (a.inv (K.refl q) (C.resEl h y) (atR C y₁) (Related.trans r (atR_related y₁)))
      (Related.symm (i₁.invAt_related y₁)))

end KIso

/-- The step of a recursion respects the relation. -/
theorem StepSection.related {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {M : KripkeFamily C A ℓ'}
    {suc : KripkeFunction C A (constFamily C A A)} (t : StepSection C M suc) {q : K.P} (h : K.le q p)
    {n n' : (C.S q).El (C.resU h A)} {m : (C.S q).El (M.fam h n)} {m' : (C.S q).El (M.fam h n')}
    (rn : Related (C.S q) n n') (rm : Related (C.S q) m m') : Related (C.S q) (t.f h n m) (t.f h n' m') :=
  Related.trans (Related.symm (C.resEl_refl_related (t.f h n m)))
    (t.coh h (K.refl q) n m n' m' (Related.trans (C.resEl_refl_related n) rn)
      (Related.trans (C.resEl_refl_related m) rm))

/-! ## A code isomorphic to the natural numbers -/

/-- A code at every stage, isomorphic to the natural numbers of the core. -/
structure NatIso (Goal : Prop) (N : FullNat Goal C) : Type (max v w) where
  code : (p : K.P) → (C.S p).U 1
  code_along : ∀ {p q : K.P} (h : K.le q p), CodeAlong C h (code p) (code q)
  iso : (p : K.P) → KIso C (code p) (N.natC p)
  iso_along : ∀ {p q : K.P} (h : K.le q p), KIso.Along h (iso p) (iso q)

namespace NatIso

variable {Goal : Prop} {N : FullNat Goal C} (I : NatIso Goal N)

/-- Zero: the inverse of the isomorphism at zero. -/
def zero (p : K.P) : (C.S p).El (I.code p) :=
  (I.iso p).invAt (N.zero p)

/-- The successor: the successor of the core between the isomorphism and its inverse. -/
def succ (p : K.P) : KripkeFunction C (I.code p) (constFamily C (I.code p) (I.code p)) :=
  KripkeFunction.compC (I.iso p).inv (KripkeFunction.compC (N.succ p) (I.iso p).to)

/-- The numerals: the inverse of the isomorphism at the numerals. -/
def num (p : K.P) (k : Nat) : (C.S p).El (I.code p) :=
  (I.iso p).invAt (N.num p k)

theorem zero_along {p q : K.P} (h : K.le q p) : ElAlong C h (I.zero p) (I.zero q) :=
  KIso.invAt_along (I.iso_along h) (N.zero_along h)

theorem succ_along {p q : K.P} (h : K.le q p) : FunctionAlong C h (I.succ p) (I.succ q) :=
  KripkeFunction.compC_along h (I.iso_along h).inv
    (KripkeFunction.compC_along h (N.succ_along h) (I.iso_along h).to)

theorem num_zero (p : K.P) : (C.S p).Eqv _ (I.num p 0) (I.zero p) :=
  Related.eqv ((I.iso p).invAt_congr (Related.of_eqv (N.num_zero p)))

theorem num_succ (p : K.P) (k : Nat) :
    Related (C.S p) (I.num p (k + 1)) ((I.succ p).f (K.refl p) (atR C (I.num p k))) :=
  Related.trans ((I.iso p).invAt_related (N.num p (k + 1)))
    (fun_related (I.iso p).inv (K.refl p)
      (Related.trans (Related.symm (atR_related (N.num p (k + 1))))
        (Related.trans (N.num_succ p k)
          (fun_related (N.succ p) (K.refl p)
            (Related.symm (Related.trans ((I.iso p).to_invAt (N.num p k)) (atR_related (N.num p k))))))))

theorem num_inj (p : K.P) (k k' : Nat) (e : (C.S p).Eqv _ (I.num p k) (I.num p k')) (g : k = k' → Goal) : Goal :=
  N.num_inj p k k' (Related.eqv ((I.iso p).invAt_inj (Related.of_eqv e))) g

/-- The isomorphism sends the numerals to the numerals. -/
theorem to_num (p : K.P) (k : Nat) :
    Related (C.S p) ((I.iso p).to.f (K.refl p) (atR C (I.num p k))) (N.num p k) :=
  (I.iso p).to_invAt (N.num p k)

/-! ### The recursor -/

section Rec

variable {p : K.P} {ℓ' : Nat} (M : KripkeFamily C (I.code p) ℓ')

/-- The motive over the natural numbers of the core. -/
def motive : KripkeFamily C (N.natC p) ℓ' :=
  M.comap (I.iso p).inv

theorem zeroCode : (C.S p).CodeEq (M.at (I.zero p)) ((I.motive M).at (N.zero p)) :=
  M.fam_related (K.refl p) ((I.iso p).atR_invAt (N.zero p))

/-- The base case over the natural numbers of the core. -/
def zeroB (z : (C.S p).El (M.at (I.zero p))) : (C.S p).El ((I.motive M).at (N.zero p)) :=
  (C.S p).cast (I.zeroCode M) z

theorem zeroB_related (z : (C.S p).El (M.at (I.zero p))) : Related (C.S p) (I.zeroB M z) z :=
  Related.symm (Related.cast (I.zeroCode M) z)

theorem stepCode {q : K.P} (h : K.le q p) (n : (C.S q).El (C.resU h (N.natC p))) :
    (C.S q).CodeEq (M.fam h ((I.succ p).f h ((I.iso p).inv.f h n))) ((I.motive M).fam h ((N.succ p).f h n)) :=
  M.fam_related h (fun_related (I.iso p).inv h (fun_related (N.succ p) h ((I.iso p).to_inv h n)))

/-- The value of the step over the natural numbers of the core. -/
def stepVal (t : StepSection C M (I.succ p)) {q : K.P} (h : K.le q p) (n : (C.S q).El (C.resU h (N.natC p)))
    (m : (C.S q).El ((I.motive M).fam h n)) : (C.S q).El ((I.motive M).fam h ((N.succ p).f h n)) :=
  (C.S q).cast (I.stepCode M h n) (t.f h ((I.iso p).inv.f h n) m)

theorem stepVal_related (t : StepSection C M (I.succ p)) {q : K.P} (h : K.le q p)
    (n : (C.S q).El (C.resU h (N.natC p))) (m : (C.S q).El ((I.motive M).fam h n)) :
    Related (C.S q) (I.stepVal M t h n m) (t.f h ((I.iso p).inv.f h n) m) :=
  Related.symm (Related.cast (I.stepCode M h n) (t.f h ((I.iso p).inv.f h n) m))

/-- The step over the natural numbers of the core. -/
def stepB (t : StepSection C M (I.succ p)) : StepSection C (I.motive M) (N.succ p) where
  f := fun {_} h n m => I.stepVal M t h n m
  coh := fun {_ _} h h' n m n' m' rn rm =>
    Related.trans (C.resEl_related h' (I.stepVal_related M t h n m))
      (Related.trans
        (t.coh h h' ((I.iso p).inv.f h n) m ((I.iso p).inv.f (K.trans h' h) n') m'
          (fun_res_related (I.iso p).inv h h' n n' rn) rm)
        (Related.symm (I.stepVal_related M t (K.trans h' h) n' m')))

/-- The recursor of the core at the motive, the base case and the step over its natural numbers. -/
def recB (z : (C.S p).El (M.at (I.zero p))) (t : StepSection C M (I.succ p)) :
    KripkeFunction C (N.natC p) (I.motive M) :=
  N.natRec (I.motive M) (I.zeroB M z) (I.stepB M t)

theorem recCode {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h (I.code p))) :
    (C.S q).CodeEq ((I.motive M).fam h ((I.iso p).to.f h x)) (M.fam h x) :=
  M.fam_related h ((I.iso p).inv_to h x)

/-- The value of the recursor. -/
def recVal (z : (C.S p).El (M.at (I.zero p))) (t : StepSection C M (I.succ p)) {q : K.P} (h : K.le q p)
    (x : (C.S q).El (C.resU h (I.code p))) : (C.S q).El (M.fam h x) :=
  (C.S q).cast (I.recCode M h x) ((I.recB M z t).f h ((I.iso p).to.f h x))

theorem recVal_related (z : (C.S p).El (M.at (I.zero p))) (t : StepSection C M (I.succ p)) {q : K.P}
    (h : K.le q p) (x : (C.S q).El (C.resU h (I.code p))) :
    Related (C.S q) (I.recVal M z t h x) ((I.recB M z t).f h ((I.iso p).to.f h x)) :=
  Related.symm (Related.cast (I.recCode M h x) ((I.recB M z t).f h ((I.iso p).to.f h x)))

theorem recVal_resp (z : (C.S p).El (M.at (I.zero p))) (t : StepSection C M (I.succ p)) {q : K.P}
    (h : K.le q p) {x x' : (C.S q).El (C.resU h (I.code p))} (r : Related (C.S q) x x') :
    Related (C.S q) (I.recVal M z t h x) (I.recVal M z t h x') :=
  Related.trans (I.recVal_related M z t h x)
    (Related.trans (fun_related (I.recB M z t) h (fun_related (I.iso p).to h r))
      (Related.symm (I.recVal_related M z t h x')))

theorem recVal_res (z : (C.S p).El (M.at (I.zero p))) (t : StepSection C M (I.succ p)) {q s : K.P}
    (h : K.le q p) (h' : K.le s q) (x : (C.S q).El (C.resU h (I.code p)))
    (x' : (C.S s).El (C.resU (K.trans h' h) (I.code p))) (r : Related (C.S s) (C.resEl h' x) x') :
    Related (C.S s) (C.resEl h' (I.recVal M z t h x)) (I.recVal M z t (K.trans h' h) x') :=
  Related.trans (C.resEl_related h' (I.recVal_related M z t h x))
    (Related.trans
      (fun_res_related (I.recB M z t) h h' ((I.iso p).to.f h x) ((I.iso p).to.f (K.trans h' h) x')
        (fun_res_related (I.iso p).to h h' x x' r))
      (Related.symm (I.recVal_related M z t (K.trans h' h) x')))

/-- **The recursor**: the recursor of the core at the value of the isomorphism. -/
def natRec (z : (C.S p).El (M.at (I.zero p))) (t : StepSection C M (I.succ p)) : KripkeFunction C (I.code p) M where
  f := fun {_} h x => I.recVal M z t h x
  resp := fun {_} h {_ _} r => Related.hEqv (I.recVal_resp M z t h (Related.of_eqv r)) _
  nat := fun {_ _} h h' y => Related.hEqv (I.recVal_res M z t h h' y (resR C h h' y) (resR_related h h' y)) _

theorem natRec_zero (z : (C.S p).El (M.at (I.zero p))) (t : StepSection C M (I.succ p)) {q : K.P}
    (h : K.le q p) : Related (C.S q) ((I.natRec M z t).f h (C.resEl h (I.zero p))) (C.resEl h z) :=
  Related.trans (I.recVal_related M z t h (C.resEl h (I.zero p)))
    (Related.trans (fun_related (I.recB M z t) h ((I.iso p).to_res_invAt h (N.zero p)))
      (Related.trans (N.natRec_zero (I.motive M) (I.zeroB M z) (I.stepB M t) h)
        (C.resEl_related h (I.zeroB_related M z))))

theorem natRec_succ (z : (C.S p).El (M.at (I.zero p))) (t : StepSection C M (I.succ p)) {q : K.P}
    (h : K.le q p) (n : (C.S q).El (C.resU h (I.code p))) :
    Related (C.S q) ((I.natRec M z t).f h ((I.succ p).f h n)) (t.f h n ((I.natRec M z t).f h n)) :=
  Related.trans (I.recVal_related M z t h ((I.succ p).f h n))
    (Related.trans
      (fun_related (I.recB M z t) h ((I.iso p).to_inv h ((N.succ p).f h ((I.iso p).to.f h n))))
      (Related.trans
        (Related.of_eqv (N.natRec_succ (I.motive M) (I.zeroB M z) (I.stepB M t) h ((I.iso p).to.f h n)))
        (Related.trans (I.stepVal_related M t h ((I.iso p).to.f h n) ((I.recB M z t).f h ((I.iso p).to.f h n)))
          (t.related h ((I.iso p).inv_to h n) (Related.symm (I.recVal_related M z t h n))))))

end Rec

theorem motive_along {p q : K.P} (h : K.le q p) {ℓ' : Nat} {M : KripkeFamily C (I.code p) ℓ'}
    {M₁ : KripkeFamily C (I.code q) ℓ'} (cM : FamilyAlong C h M M₁) :
    FamilyAlong C h (I.motive M) (I.motive M₁) :=
  KripkeFamily.comap_along h cM (I.iso_along h).inv

theorem zeroB_along {p q : K.P} (h : K.le q p) {ℓ' : Nat} {M : KripkeFamily C (I.code p) ℓ'}
    {M₁ : KripkeFamily C (I.code q) ℓ'} {z : (C.S p).El (M.at (I.zero p))} {z₁ : (C.S q).El (M₁.at (I.zero q))}
    (cz : ElAlong C h z z₁) : ElAlong C h (I.zeroB M z) (I.zeroB M₁ z₁) :=
  Related.trans (C.resEl_related h (I.zeroB_related M z)) (Related.trans cz (Related.symm (I.zeroB_related M₁ z₁)))

theorem stepB_along {p q : K.P} (h : K.le q p) {ℓ' : Nat} {M : KripkeFamily C (I.code p) ℓ'}
    {M₁ : KripkeFamily C (I.code q) ℓ'} {t : StepSection C M (I.succ p)} {t₁ : StepSection C M₁ (I.succ q)}
    (ct : StepAlong C h t t₁) : StepAlong C h (I.stepB M t) (I.stepB M₁ t₁) :=
  fun {_} h' n m n₁ m₁ rn rm =>
    Related.trans (I.stepVal_related M t (K.trans h' h) n m)
      (Related.trans
        (ct h' ((I.iso p).inv.f (K.trans h' h) n) m ((I.iso q).inv.f h' n₁) m₁ ((I.iso_along h).inv h' n n₁ rn) rm)
        (Related.symm (I.stepVal_related M₁ t₁ h' n₁ m₁)))

theorem natRec_along {p q : K.P} (h : K.le q p) {ℓ' : Nat} {M : KripkeFamily C (I.code p) ℓ'}
    {M₁ : KripkeFamily C (I.code q) ℓ'} {z : (C.S p).El (M.at (I.zero p))} {z₁ : (C.S q).El (M₁.at (I.zero q))}
    {t : StepSection C M (I.succ p)} {t₁ : StepSection C M₁ (I.succ q)} (cM : FamilyAlong C h M M₁)
    (cz : ElAlong C h z z₁) (ct : StepAlong C h t t₁) :
    FunctionAlong C h (I.natRec M z t) (I.natRec M₁ z₁ t₁) :=
  fun {_} h' y y₁ r =>
    Related.trans (I.recVal_related M z t (K.trans h' h) y)
      (Related.trans
        (N.natRec_along h (I.motive_along h cM) (I.zeroB_along h cz) (I.stepB_along h ct) h'
          ((I.iso p).to.f (K.trans h' h) y) ((I.iso q).to.f h' y₁) ((I.iso_along h).to h' y y₁ r))
        (Related.symm (I.recVal_related M₁ z₁ t₁ h' y₁)))

/-- **The natural numbers of a code isomorphic to the natural numbers.** -/
def full : FullNat Goal C where
  natC := I.code
  zero := I.zero
  succ := I.succ
  nat_along := fun {_ _} h => I.code_along h
  zero_along := fun {_ _} h => I.zero_along h
  succ_along := fun {_ _} h => I.succ_along h
  natRec := fun {_ _} M z t => I.natRec M z t
  natRec_zero := fun {_ _} M z t {_} h => I.natRec_zero M z t h
  natRec_succ := fun {_ _} M z t {_} h n => Related.eqv (I.natRec_succ M z t h n)
  natRec_along := fun {_ _} h {_ _ _ _ _ _ _} cM cz ct => I.natRec_along h cM cz ct
  num := I.num
  num_zero := I.num_zero
  num_succ := I.num_succ
  num_inj := I.num_inj

end NatIso

/-! ## The natural numbers of the named codes -/

/-- A code of named codes at every stage, isomorphic to the natural numbers of the core. -/
structure NatCmp (Goal : Prop) (N : FullNat Goal C) (D : Deco C) : Type (max v w) where
  natC : (p : K.P) → (D.core.S p).U 1
  nat_along : ∀ {p q : K.P} (h : K.le q p), CodeAlong D.core h (natC p) (natC q)
  iso : (p : K.P) → KIso C (natC p).1 (N.natC p)
  iso_along : ∀ {p q : K.P} (h : K.le q p), KIso.Along h (iso p) (iso q)

namespace NatCmp

variable {Goal : Prop} {N : FullNat Goal C} {D : Deco C} (X : NatCmp Goal N D)

/-- The codes of the named codes, with the isomorphisms. -/
def toIso : NatIso Goal N where
  code := fun p => (X.natC p).1
  code_along := fun {_ _} h => X.nat_along h
  iso := X.iso
  iso_along := fun {_ _} h => X.iso_along h

/-- The natural numbers on the codes of the named codes. -/
def bare : FullNat Goal C :=
  X.toIso.full

/-- The successor on the named codes. -/
def succ (p : K.P) : KripkeFunction D.core (X.natC p) (constFamily D.core (X.natC p) (X.natC p)) :=
  D.funOfFst (B := constFamily D.core (X.natC p) (X.natC p)) (X.toIso.succ p)

/-- The step on the codes of a step on the named codes. -/
def stepFst {p : K.P} {ℓ' : Nat} {M : KripkeFamily D.core (X.natC p) ℓ'} (t : StepSection D.core M (X.succ p)) :
    StepSection C (D.famFst M) (X.toIso.succ p) where
  f := fun {_} h n m => t.f h n m
  coh := fun {_ _} h h' n m n' m' rn rm => t.coh h h' n m n' m' rn rm

/-- The recursor on the named codes. -/
def natRec {p : K.P} {ℓ' : Nat} (M : KripkeFamily D.core (X.natC p) ℓ')
    (z : (D.core.S p).El (M.at (X.toIso.zero p))) (t : StepSection D.core M (X.succ p)) :
    KripkeFunction D.core (X.natC p) M :=
  D.funOfFst (X.toIso.natRec (D.famFst M) z (X.stepFst t))

/-- **The natural numbers of the named codes**: the code `natC`, with zero, successor, numerals and the recursor of
the core carried along the isomorphism. -/
def full : FullNat Goal D.core where
  natC := X.natC
  zero := X.toIso.zero
  succ := X.succ
  nat_along := fun {_ _} h => X.nat_along h
  zero_along := fun {_ _} h => X.toIso.zero_along h
  succ_along := fun {_ _} h => X.toIso.succ_along h
  natRec := fun {_ _} M z t => X.natRec M z t
  natRec_zero := fun {_ _} M z t {_} h => X.toIso.natRec_zero (D.famFst M) z (X.stepFst t) h
  natRec_succ := fun {_ _} M z t {_} h n => Related.eqv (X.toIso.natRec_succ (D.famFst M) z (X.stepFst t) h n)
  natRec_along := fun {_ _} h {_ M M₁ z z₁ t t₁} cM cz ct =>
    X.toIso.natRec_along h (M := D.famFst M) (M₁ := D.famFst M₁) (z := z) (z₁ := z₁) (t := X.stepFst t)
      (t₁ := X.stepFst t₁) cM cz ct
  num := X.toIso.num
  num_zero := X.toIso.num_zero
  num_succ := X.toIso.num_succ
  num_inj := X.toIso.num_inj

theorem full_natC : X.full.natC = X.natC :=
  rfl

/-- The isomorphism sends the numerals of the named codes to the numerals of the core. -/
theorem full_num (p : K.P) (k : Nat) :
    Related (C.S p) ((X.iso p).to.f (K.refl p) (atR C (X.full.num p k))) (N.num p k) :=
  X.toIso.to_num p k

end NatCmp

end SheafModel
