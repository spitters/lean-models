/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.StepPi
import SheafModel.TowerSig

/-!
# Dependent sums of the general step from `n` universes to `n + 1`

`stepSig S : FullSig S.core`, for the data `S : StepBase Goal K n` of a step. This is `SheafModel/TowerSig.lean` with
the presheaf model replaced by the model above `S.B`. The sums are formed by the kind of the level of the sum.

* At the level `0` and at a level above `n` the sum is that of the model above on the first components
  (`StepSig.directSig`).
* At a level from `1` to `n` the levels of the two arguments are at most `n` too, and the sum is that of the model
  below on the codes of the model below of the arguments (`StepSig.lowSig`).

`SigAt`, the part of a `FullSig` at fixed levels, and the congruences `FullSig.fst_congr`, `FullSig.snd_congr`,
`FullSig.pair_congr` are those of `SheafModel/TowerSig.lean`.
-/

set_option autoImplicit false

universe v w

namespace SheafModel

open Sheaf

namespace StepSig

open StepPi

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (S : StepBase.{v, w} Goal K n)

/-! ## The direct path -/

/-- **The sums of the step at a level formed directly**: those of the model above. -/
def directSig {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) (hd : ℓ'' = 0 ∨ n < ℓ'') :
    SigAt S.core ℓ ℓ' ℓ'' where
  sig := fun {_} A B => StepBase.hiCode (S.B.sig.sig e A.1 (S.deco.famFst B)) hd
  pair := fun {_ A B} a b => S.B.sig.pair e (A := A.1) (B := S.deco.famFst B) a b
  fst := fun {_ A B} x => S.B.sig.fst e (A := A.1) (B := S.deco.famFst B) x
  snd := fun {_ A B} x => S.B.sig.snd e (A := A.1) (B := S.deco.famFst B) x
  sig_along := fun {_ _} h {A A₁ B B₁} cA cB =>
    S.B.sig.sig_along h e (A := A.1) (A₁ := A₁.1) (B := S.deco.famFst B) (B₁ := S.deco.famFst B₁) cA
      (fun h' y y₁ r => cB h' y y₁ r)
  pair_along := fun {_ _} h {A A₁ B B₁} cA cB a b a₁ b₁ ra rb =>
    S.B.sig.pair_along h e (A := A.1) (A₁ := A₁.1) (B := S.deco.famFst B) (B₁ := S.deco.famFst B₁) cA
      (fun h' y y₁ r => cB h' y y₁ r) a b a₁ b₁ ra rb
  fst_along := fun {_ _} h {A A₁ B B₁} cA cB x x₁ r =>
    S.B.sig.fst_along h e (A := A.1) (A₁ := A₁.1) (B := S.deco.famFst B) (B₁ := S.deco.famFst B₁) cA
      (fun h' y y₁ r => cB h' y y₁ r) x x₁ r
  snd_along := fun {_ _} h {A A₁ B B₁} cA cB x x₁ r =>
    S.B.sig.snd_along h e (A := A.1) (A₁ := A₁.1) (B := S.deco.famFst B) (B₁ := S.deco.famFst B₁) cA
      (fun h' y y₁ r => cB h' y y₁ r) x x₁ r
  fst_pair := fun {_ A B} a b => S.B.sig.fst_pair e (A := A.1) (B := S.deco.famFst B) a b
  snd_pair := fun {_ A B} a b => S.B.sig.snd_pair e (A := A.1) (B := S.deco.famFst B) a b
  pair_eta := fun {_ A B} x => S.B.sig.pair_eta e (A := A.1) (B := S.deco.famFst B) x

/-! ## The low path -/

/-- The element of the code of the step of an element of the model below, along an arrow. -/
theorem ofElT_along {p q : K.P} (hq : K.le q p) {ℓ : Nat} {X : (S.T.C.S p).U ℓ} {X₁ : (S.T.C.S q).U ℓ}
    (h : ℓ ≤ n) (y : (S.T.C.S p).El X) (y₁ : (S.T.C.S q).El X₁) (r : ElAlong S.T.C hq y y₁) :
    ElAlong S.core hq (S.ofElT h y) (S.ofElT h y₁) :=
  (elAlong_iff S hq h _ _).mpr (Related.trans (S.T.C.resEl_related hq (S.elT_ofElT h y))
    (Related.trans r (Related.symm (S.elT_ofElT h y₁))))

/-- The element of a code of the step of an element of its code of the model below, along an arrow. -/
theorem elT'_along {p q : K.P} (hq : K.le q p) {ℓ : Nat} {A : (S.core.S p).U ℓ} {A₁ : (S.core.S q).U ℓ}
    (hA : ℓ ≤ n) (y : (S.T.C.S p).El (S.codeT A hA)) (y₁ : (S.T.C.S q).El (S.codeT A₁ hA))
    (r : ElAlong S.T.C hq y y₁) : ElAlong S.core hq (S.elT' A hA y) (S.elT' A₁ hA y₁) :=
  (elAlong_iff S hq hA _ _).mpr (Related.trans (S.T.C.resEl_related hq (Related.of_eqv (S.elT_elT' A hA y)))
    (Related.trans r (Related.symm (Related.of_eqv (S.elT_elT' A₁ hA y₁)))))

/-- **The code of the model below of the value of a family at an element is the value of the family of the model
below at an element of the model below related to the element of the model below of the element.** -/
theorem at_codeT {p : K.P} {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} (hA : ℓ ≤ n) (hB : ℓ' ≤ n)
    (B : KripkeFamily S.core A ℓ') (a : (S.core.S p).El A) (y : (S.T.C.S p).El (S.codeT A hA))
    (r : Related (S.T.C.S p) (S.elT A hA a) y) :
    (S.T.C.S p).CodeEq (S.codeT (B.at a) hB) ((famT S hA hB B).at y) :=
  ((S.T.C.S p).codeEq_equiv ℓ').trans
    (((S.T.C.S p).codeEq_equiv ℓ').symm (famT_elRes S hA hB B (K.refl p) (atR S.core a)))
    ((famT S hA hB B).resp_related _ _
      (Related.trans (S.elRes_related A hA (K.refl p) (atR S.core a))
        (Related.trans ((S.elT_related_iff hA (atR S.core a) a).mp (Related.symm (Related.cast _ a)))
          (Related.trans r (Related.cast _ y)))))

/-- The element of the model below of an element of a value of a family, in the value of the family of the model
below. -/
def toAt {p : K.P} {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} (hA : ℓ ≤ n) (hB : ℓ' ≤ n)
    (B : KripkeFamily S.core A ℓ') (a : (S.core.S p).El A) (y : (S.T.C.S p).El (S.codeT A hA))
    (r : Related (S.T.C.S p) (S.elT A hA a) y) (b : (S.core.S p).El (B.at a)) :
    (S.T.C.S p).El ((famT S hA hB B).at y) :=
  (S.T.C.S p).cast (at_codeT S hA hB B a y r) (S.elT (B.at a) hB b)

/-- The element of a value of a family of an element of the value of the family of the model below. -/
def ofAt {p : K.P} {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} (hA : ℓ ≤ n) (hB : ℓ' ≤ n)
    (B : KripkeFamily S.core A ℓ') (a : (S.core.S p).El A) (y : (S.T.C.S p).El (S.codeT A hA))
    (r : Related (S.T.C.S p) (S.elT A hA a) y) (z : (S.T.C.S p).El ((famT S hA hB B).at y)) :
    (S.core.S p).El (B.at a) :=
  S.elT' (B.at a) hB ((S.T.C.S p).cast (((S.T.C.S p).codeEq_equiv ℓ').symm (at_codeT S hA hB B a y r)) z)

theorem toAt_related {p : K.P} {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} (hA : ℓ ≤ n) (hB : ℓ' ≤ n)
    (B : KripkeFamily S.core A ℓ') (a : (S.core.S p).El A) (y : (S.T.C.S p).El (S.codeT A hA))
    (r : Related (S.T.C.S p) (S.elT A hA a) y) (b : (S.core.S p).El (B.at a)) :
    Related (S.T.C.S p) (toAt S hA hB B a y r b) (S.elT (B.at a) hB b) :=
  Related.symm (Related.cast _ _)

theorem elT_ofAt {p : K.P} {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} (hA : ℓ ≤ n) (hB : ℓ' ≤ n)
    (B : KripkeFamily S.core A ℓ') (a : (S.core.S p).El A) (y : (S.T.C.S p).El (S.codeT A hA))
    (r : Related (S.T.C.S p) (S.elT A hA a) y) (z : (S.T.C.S p).El ((famT S hA hB B).at y)) :
    Related (S.T.C.S p) (S.elT (B.at a) hB (ofAt S hA hB B a y r z)) z :=
  Related.trans (Related.of_eqv (S.elT_elT' _ hB _)) (Related.symm (Related.cast _ _))

/-- **The sums of the step at a level from `1` to `n`**: those of the model below. -/
def lowSig {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) (h₂ : ℓ'' ≤ n) : SigAt S.core ℓ ℓ' ℓ'' where
  sig := fun {_} A B =>
    S.ofCodeT (S.T.sig.sig e (S.codeT A (Tower.sig_left_le e h₂))
      (famT S (Tower.sig_left_le e h₂) (Tower.sig_right_le e h₂) B)) h₂
  pair := fun {_ A B} a b => S.ofElT h₂ (S.T.sig.pair e (S.elT A (Tower.sig_left_le e h₂) a)
    (toAt S (Tower.sig_left_le e h₂) (Tower.sig_right_le e h₂) B a _ (Related.refl _) b))
  fst := fun {_ A _} x => S.elT' A (Tower.sig_left_le e h₂) (S.T.sig.fst e (S.toElT h₂ x))
  snd := fun {_ A B} x => ofAt S (Tower.sig_left_le e h₂) (Tower.sig_right_le e h₂) B _ _
    (Related.of_eqv (S.elT_elT' A (Tower.sig_left_le e h₂) _)) (S.T.sig.snd e (S.toElT h₂ x))
  sig_along := fun {_ q} h {A A₁ _ _} cA cB =>
    ((S.core.S q).codeEq_equiv ℓ'').trans (S.ofCodeT_res h _ h₂)
      (S.ofCodeT_congr h₂ (S.T.sig.sig_along h e ((codeAlong_iff S h A A₁ (Tower.sig_left_le e h₂)).mp cA)
        (famT_along S h (Tower.sig_left_le e h₂) (Tower.sig_right_le e h₂) cB)))
  pair_along := fun {_ _} h {A A₁ B B₁} cA cB a b a₁ b₁ ra rb =>
    ofElT_along S h h₂ _ _ (S.T.sig.pair_along h e ((codeAlong_iff S h A A₁ (Tower.sig_left_le e h₂)).mp cA)
      (famT_along S h (Tower.sig_left_le e h₂) (Tower.sig_right_le e h₂) cB) _ _ _ _
      ((elAlong_iff S h (Tower.sig_left_le e h₂) a a₁).mp ra)
      (Related.trans
        (S.T.C.resEl_related h
          (toAt_related S (Tower.sig_left_le e h₂) (Tower.sig_right_le e h₂) B a _ _ b))
        (Related.trans ((elAlong_iff S h (Tower.sig_right_le e h₂) b b₁).mp rb)
          (Related.symm (toAt_related S (Tower.sig_left_le e h₂) (Tower.sig_right_le e h₂) B₁ a₁ _ _ b₁)))))
  fst_along := fun {_ _} h {A A₁ _ _} cA cB x x₁ r =>
    elT'_along S h (Tower.sig_left_le e h₂) _ _
      (S.T.sig.fst_along h e ((codeAlong_iff S h A A₁ (Tower.sig_left_le e h₂)).mp cA)
        (famT_along S h (Tower.sig_left_le e h₂) (Tower.sig_right_le e h₂) cB) _ _
        (toElT_along S h h₂ x x₁ r))
  snd_along := fun {_ _} h {A A₁ _ _} cA cB x x₁ r =>
    elT'_along S h (Tower.sig_right_le e h₂) _ _
      (Related.trans (S.T.C.resEl_related h (Related.symm (Related.cast _ _)))
        (Related.trans
          (S.T.sig.snd_along h e ((codeAlong_iff S h A A₁ (Tower.sig_left_le e h₂)).mp cA)
            (famT_along S h (Tower.sig_left_le e h₂) (Tower.sig_right_le e h₂) cB) _ _
            (toElT_along S h h₂ x x₁ r))
          (Related.cast _ _)))
  fst_pair := fun {_ A _} _ _ =>
    Related.eqv ((S.elT_related_iff (Tower.sig_left_le e h₂) _ _).mpr
      (Related.trans (Related.of_eqv (S.elT_elT' A (Tower.sig_left_le e h₂) _))
        (Related.trans (S.T.sig.fst_congr e (Related.of_eqv (S.toElT_ofElT h₂ _)))
          (Related.of_eqv (S.T.sig.fst_pair e _ _)))))
  snd_pair := fun {_ _ B} a b =>
    (S.elT_related_iff (Tower.sig_right_le e h₂) _ _).mpr
      (Related.trans (elT_ofAt S (Tower.sig_left_le e h₂) (Tower.sig_right_le e h₂) B _ _ _ _)
        (Related.trans (S.T.sig.snd_congr e (Related.of_eqv (S.toElT_ofElT h₂ _)))
          (Related.trans (S.T.sig.snd_pair e _ _)
            (toAt_related S (Tower.sig_left_le e h₂) (Tower.sig_right_le e h₂) B a _ _ b))))
  pair_eta := fun {_ A B} x =>
    Related.eqv ((S.elT_related_iff h₂ _ _).mpr
      (Related.trans (S.elT_ofElT h₂ _)
        (Related.trans
          (S.T.sig.pair_congr e (Related.of_eqv (S.elT_elT' A (Tower.sig_left_le e h₂) _))
            (Related.trans (toAt_related S (Tower.sig_left_le e h₂) (Tower.sig_right_le e h₂) B _ _ _ _)
              (elT_ofAt S (Tower.sig_left_le e h₂) (Tower.sig_right_le e h₂) B _ _ _ _)))
          (Related.trans (Related.of_eqv (S.T.sig.pair_eta e (S.toElT h₂ x))) (S.toElT_related h₂ x)))))

/-! ## The dependent sums of the step -/

/-- The sums of the step at fixed levels, by the kind of the level of the sum. -/
def sigAt {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) : SigAt S.core ℓ ℓ' ℓ'' :=
  match Tower.lvl n ℓ'' with
  | .direct h => directSig S e h
  | .low _ h₂ => lowSig S e h₂

end StepSig

/-- **The dependent sums of the general step from `n` universes to `n + 1`**: those of the model above at the level
`0` and the levels above `n`, those of the model below at the levels `1` to `n`. -/
def stepSig {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (S : StepBase.{v, w} Goal K n) : FullSig S.core where
  sig := fun {_ _ _ _} e A B => (StepSig.sigAt S e).sig A B
  pair := fun {_ _ _ _} e {_ _} a b => (StepSig.sigAt S e).pair a b
  fst := fun {_ _ _ _} e {_ _} x => (StepSig.sigAt S e).fst x
  snd := fun {_ _ _ _} e {_ _} x => (StepSig.sigAt S e).snd x
  sig_along := fun {_ _} h {_ _ _} e {_ _ _ _} cA cB => (StepSig.sigAt S e).sig_along h cA cB
  pair_along := fun {_ _} h {_ _ _} e {_ _ _ _} cA cB a b a₁ b₁ ra rb =>
    (StepSig.sigAt S e).pair_along h cA cB a b a₁ b₁ ra rb
  fst_along := fun {_ _} h {_ _ _} e {_ _ _ _} cA cB x x₁ r => (StepSig.sigAt S e).fst_along h cA cB x x₁ r
  snd_along := fun {_ _} h {_ _ _} e {_ _ _ _} cA cB x x₁ r => (StepSig.sigAt S e).snd_along h cA cB x x₁ r
  fst_pair := fun {_ _ _ _} e {_ _} a b => (StepSig.sigAt S e).fst_pair a b
  snd_pair := fun {_ _ _ _} e {_ _} a b => (StepSig.sigAt S e).snd_pair a b
  pair_eta := fun {_ _ _ _} e {_ _} x => (StepSig.sigAt S e).pair_eta x

end SheafModel
