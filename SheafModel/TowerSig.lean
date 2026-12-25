/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.TowerConv
import SheafModel.PresheafFull

/-!
# Dependent sums of the step from `n` universes to `n + 1`

`Tower.towerSig T P : FullSig (Tower.core T.C n)`: the dependent sums of the step, by the kind of the level of the sum.

* At a level above `n` the sum is that of the presheaf model on the first components (`Tower.directSig`).
* At a level from `1` to `n` the levels of the two arguments are at most `n` too, and the sum is that of the model below
  on the codes of `T` of the arguments (`Tower.lowSig`).

`SigAt C ℓ ℓ' ℓ''` is the part of a `FullSig` at fixed levels; `FullSig.fst_congr`, `FullSig.snd_congr` and
`FullSig.pair_congr` are the congruences of the operations of a `FullSig`, from the clauses along the identity.
-/

set_option autoImplicit false

universe u v w

namespace SheafModel

open Sheaf

/-! ## Dependent sums at fixed levels, and congruences -/

section General

variable {K : BasePreorder.{v}}

/-- **The part of a `FullSig` at fixed levels.** -/
structure SigAt (C : KripkeCore.{v, w} K) (ℓ ℓ' ℓ'' : Nat) : Type (max v w) where
  sig : ∀ {p : K.P} (A : (C.S p).U ℓ), KripkeFamily C A ℓ' → (C.S p).U ℓ''
  pair : ∀ {p : K.P} {A : (C.S p).U ℓ} {B : KripkeFamily C A ℓ'} (a : (C.S p).El A), (C.S p).El (B.at a) →
    (C.S p).El (sig A B)
  fst : ∀ {p : K.P} {A : (C.S p).U ℓ} {B : KripkeFamily C A ℓ'}, (C.S p).El (sig A B) → (C.S p).El A
  snd : ∀ {p : K.P} {A : (C.S p).U ℓ} {B : KripkeFamily C A ℓ'} (x : (C.S p).El (sig A B)),
    (C.S p).El (B.at (fst x))
  sig_along : ∀ {p q : K.P} (h : K.le q p) {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ} {B : KripkeFamily C A ℓ'}
    {B₁ : KripkeFamily C A₁ ℓ'}, CodeAlong C h A A₁ → FamilyAlong C h B B₁ → CodeAlong C h (sig A B) (sig A₁ B₁)
  pair_along : ∀ {p q : K.P} (h : K.le q p) {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ} {B : KripkeFamily C A ℓ'}
    {B₁ : KripkeFamily C A₁ ℓ'}, CodeAlong C h A A₁ → FamilyAlong C h B B₁ →
    ∀ (a : (C.S p).El A) (b : (C.S p).El (B.at a)) (a₁ : (C.S q).El A₁) (b₁ : (C.S q).El (B₁.at a₁)),
      ElAlong C h a a₁ → ElAlong C h b b₁ → ElAlong C h (pair a b) (pair a₁ b₁)
  fst_along : ∀ {p q : K.P} (h : K.le q p) {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ} {B : KripkeFamily C A ℓ'}
    {B₁ : KripkeFamily C A₁ ℓ'}, CodeAlong C h A A₁ → FamilyAlong C h B B₁ →
    ∀ (x : (C.S p).El (sig A B)) (x₁ : (C.S q).El (sig A₁ B₁)), ElAlong C h x x₁ → ElAlong C h (fst x) (fst x₁)
  snd_along : ∀ {p q : K.P} (h : K.le q p) {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ} {B : KripkeFamily C A ℓ'}
    {B₁ : KripkeFamily C A₁ ℓ'}, CodeAlong C h A A₁ → FamilyAlong C h B B₁ →
    ∀ (x : (C.S p).El (sig A B)) (x₁ : (C.S q).El (sig A₁ B₁)), ElAlong C h x x₁ → ElAlong C h (snd x) (snd x₁)
  fst_pair : ∀ {p : K.P} {A : (C.S p).U ℓ} {B : KripkeFamily C A ℓ'} (a : (C.S p).El A) (b : (C.S p).El (B.at a)),
    (C.S p).Eqv A (fst (pair a b)) a
  snd_pair : ∀ {p : K.P} {A : (C.S p).U ℓ} {B : KripkeFamily C A ℓ'} (a : (C.S p).El A) (b : (C.S p).El (B.at a)),
    Related (C.S p) (snd (pair a b)) b
  pair_eta : ∀ {p : K.P} {A : (C.S p).U ℓ} {B : KripkeFamily C A ℓ'} (x : (C.S p).El (sig A B)),
    (C.S p).Eqv _ (pair (fst x) (snd x)) x

variable {C : KripkeCore.{v, w} K}

/-- A family is its own restriction along the identity. -/
theorem KripkeFamily.along_refl {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} (B : KripkeFamily C A ℓ') :
    FamilyAlong C (K.refl p) B B :=
  fun _ _ _ r => B.resp_related _ _ r

namespace FullSig

/-- **Congruence of `fst`.** -/
theorem fst_congr (S : FullSig C) {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : (C.S p).U ℓ}
    {B : KripkeFamily C A ℓ'} {x x₁ : (C.S p).El (S.sig e A B)} (r : Related (C.S p) x x₁) :
    Related (C.S p) (S.fst e x) (S.fst e x₁) :=
  Related.trans (Related.symm (C.resEl_refl_related _))
    (S.fst_along (K.refl p) e (C.resU_refl A) B.along_refl x x₁ (Related.trans (C.resEl_refl_related x) r))

/-- **Congruence of `snd`.** -/
theorem snd_congr (S : FullSig C) {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : (C.S p).U ℓ}
    {B : KripkeFamily C A ℓ'} {x x₁ : (C.S p).El (S.sig e A B)} (r : Related (C.S p) x x₁) :
    Related (C.S p) (S.snd e x) (S.snd e x₁) :=
  Related.trans (Related.symm (C.resEl_refl_related _))
    (S.snd_along (K.refl p) e (C.resU_refl A) B.along_refl x x₁ (Related.trans (C.resEl_refl_related x) r))

/-- **Congruence of `pair`.** -/
theorem pair_congr (S : FullSig C) {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : (C.S p).U ℓ}
    {B : KripkeFamily C A ℓ'} {a a₁ : (C.S p).El A} {b : (C.S p).El (B.at a)} {b₁ : (C.S p).El (B.at a₁)}
    (ra : Related (C.S p) a a₁) (rb : Related (C.S p) b b₁) :
    Related (C.S p) (S.pair e a b) (S.pair e a₁ b₁) :=
  Related.trans (Related.symm (C.resEl_refl_related _))
    (S.pair_along (K.refl p) e (C.resU_refl A) B.along_refl a b a₁ b₁ (Related.trans (C.resEl_refl_related a) ra)
      (Related.trans (C.resEl_refl_related b) rb))

end FullSig

end General

namespace Tower

variable {K₁ : BasePreorder.{u + 1}} {n : Nat}

/-! ## The levels of the arguments of a sum of a level up to `n` -/

theorem le_max_l (a b : Nat) : a ≤ max a b :=
  show a ≤ (if a ≤ b then b else a) from
    (Nat.lt_or_ge b a).elim (fun h => Nat.le_of_eq (ite_eq_right (Nat.not_le_of_lt h)).symm)
      (fun h => Nat.le_trans h (Nat.le_of_eq (ite_eq_left h).symm))

theorem le_max_r (a b : Nat) : b ≤ max a b :=
  show b ≤ (if a ≤ b then b else a) from
    (Nat.lt_or_ge b a).elim
      (fun h => Nat.le_trans (Nat.le_of_lt h) (Nat.le_of_eq (ite_eq_right (Nat.not_le_of_lt h)).symm))
      (fun h => Nat.le_of_eq (ite_eq_left h).symm)

theorem le_max_one {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) : max ℓ ℓ' ≤ ℓ'' :=
  e ▸ le_max_r 1 (max ℓ ℓ')

theorem sig_left_le {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) (h : ℓ'' ≤ n) : ℓ ≤ n :=
  Nat.le_trans (le_max_l ℓ ℓ') (Nat.le_trans (le_max_one e) h)

theorem sig_right_le {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) (h : ℓ'' ≤ n) : ℓ' ≤ n :=
  Nat.le_trans (le_max_r ℓ ℓ') (Nat.le_trans (le_max_one e) h)

/-! ## The direct path -/

/-- **The sums of the step at a level formed directly**: those of the presheaf model. -/
noncomputable def directSig (TC : KripkeCore.{u + 1, u + 1} K₁) (n : Nat) {ℓ ℓ' ℓ'' : Nat}
    (e : ℓ'' = max 1 (max ℓ ℓ')) (hd : ℓ'' = 0 ∨ n < ℓ'') : SigAt (core TC n) ℓ ℓ' ℓ'' where
  sig := fun {_} A B => hiCode ((presheafFull.{u + 1} K₁).sig.sig e A.1 (Deco.famFst _ B)) hd
  pair := fun {_ A B} a b => (presheafFull.{u + 1} K₁).sig.pair e (A := A.1) (B := Deco.famFst _ B) a b
  fst := fun {_ A B} x => (presheafFull.{u + 1} K₁).sig.fst e (A := A.1) (B := Deco.famFst _ B) x
  snd := fun {_ A B} x => (presheafFull.{u + 1} K₁).sig.snd e (A := A.1) (B := Deco.famFst _ B) x
  sig_along := fun {_ _} h {A A₁ B B₁} cA cB =>
    (presheafFull.{u + 1} K₁).sig.sig_along h e (A := A.1) (A₁ := A₁.1) (B := Deco.famFst _ B)
      (B₁ := Deco.famFst _ B₁) cA (fun h' y y₁ r => cB h' y y₁ r)
  pair_along := fun {_ _} h {A A₁ B B₁} cA cB a b a₁ b₁ ra rb =>
    (presheafFull.{u + 1} K₁).sig.pair_along h e (A := A.1) (A₁ := A₁.1) (B := Deco.famFst _ B)
      (B₁ := Deco.famFst _ B₁) cA (fun h' y y₁ r => cB h' y y₁ r) a b a₁ b₁ ra rb
  fst_along := fun {_ _} h {A A₁ B B₁} cA cB x x₁ r =>
    (presheafFull.{u + 1} K₁).sig.fst_along h e (A := A.1) (A₁ := A₁.1) (B := Deco.famFst _ B)
      (B₁ := Deco.famFst _ B₁) cA (fun h' y y₁ r => cB h' y y₁ r) x x₁ r
  snd_along := fun {_ _} h {A A₁ B B₁} cA cB x x₁ r =>
    (presheafFull.{u + 1} K₁).sig.snd_along h e (A := A.1) (A₁ := A₁.1) (B := Deco.famFst _ B)
      (B₁ := Deco.famFst _ B₁) cA (fun h' y y₁ r => cB h' y y₁ r) x x₁ r
  fst_pair := fun {_ A B} a b =>
    (presheafFull.{u + 1} K₁).sig.fst_pair e (A := A.1) (B := Deco.famFst _ B) a b
  snd_pair := fun {_ A B} a b =>
    (presheafFull.{u + 1} K₁).sig.snd_pair e (A := A.1) (B := Deco.famFst _ B) a b
  pair_eta := fun {_ A B} x =>
    (presheafFull.{u + 1} K₁).sig.pair_eta e (A := A.1) (B := Deco.famFst _ B) x

/-! ## The low path -/

section Low

variable {T : FullFormers.{u + 1, u + 1} False K₁ n} (P : PropSieve T.C)

/-- The element of the code of the step of an element of `T`, along an arrow. -/
theorem ofElT_along {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ : Nat}
    {X : (T.C.S p.down).U ℓ} {X₁ : (T.C.S q.down).U ℓ} (h : ℓ ≤ n) (y : (T.C.S p.down).El X)
    (y₁ : (T.C.S q.down).El X₁) (r : ElAlong T.C hq y y₁) :
    ElAlong (core T.C n) hq (ofElT P h y) (ofElT P h y₁) :=
  (elAlong_iff P hq h _ _).mpr (Related.trans (T.C.resEl_related hq (elT_ofElT P h y))
    (Related.trans r (Related.symm (elT_ofElT P h y₁))))

/-- The element of `T` of an element of the code of the step of a code of `T`, along an arrow. -/
theorem toElT_along {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ : Nat}
    {X : (T.C.S p.down).U ℓ} {X₁ : (T.C.S q.down).U ℓ} (h : ℓ ≤ n) (x : ((core T.C n).S p).El (ofCodeT X h))
    (x₁ : ((core T.C n).S q).El (ofCodeT X₁ h)) (r : ElAlong (core T.C n) hq x x₁) :
    ElAlong T.C hq (toElT P h x) (toElT P h x₁) :=
  Related.trans (T.C.resEl_related hq (toElT_related P h x))
    (Related.trans ((elAlong_iff P hq h x x₁).mp r) (Related.symm (toElT_related P h x₁)))

/-- The element of a code of the step of an element of its code of `T`, along an arrow. -/
theorem elT'_along {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ : Nat}
    {A : ((core T.C n).S p).U ℓ} {A₁ : ((core T.C n).S q).U ℓ} (hA : ℓ ≤ n)
    (y : (T.C.S p.down).El (codeT P A hA)) (y₁ : (T.C.S q.down).El (codeT P A₁ hA)) (r : ElAlong T.C hq y y₁) :
    ElAlong (core T.C n) hq (elT' P A hA y) (elT' P A₁ hA y₁) :=
  (elAlong_iff P hq hA _ _).mpr (Related.trans (T.C.resEl_related hq (Related.of_eqv (elT_elT' P A hA y)))
    (Related.trans r (Related.symm (Related.of_eqv (elT_elT' P A₁ hA y₁)))))

/-- **The code of `T` of the value of a family at an element is the value of the family of `T` at an element of `T`
related to the element of `T` of the element.** -/
theorem at_codeT {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hB : ℓ' ≤ n) (B : KripkeFamily (core T.C n) A ℓ') (a : ((core T.C n).S p).El A)
    (y : (T.C.S p.down).El (codeT P A hA)) (r : Related (T.C.S p.down) (elT P A hA a) y) :
    (T.C.S p.down).CodeEq (codeT P (B.at a) hB) ((famT P hA hB B).at y) :=
  ((T.C.S p.down).codeEq_equiv ℓ').trans
    (((T.C.S p.down).codeEq_equiv ℓ').symm
      (famT_elRes P hA hB B ((BasePreorder.lift K₁).refl p) (atR (core T.C n) a)))
    ((famT P hA hB B).resp_related _ _
      (Related.trans (elRes_related P A hA ((BasePreorder.lift K₁).refl p) (atR (core T.C n) a))
        (Related.trans ((elT_related_iff P hA (atR (core T.C n) a) a).mp (Related.symm (Related.cast _ a)))
          (Related.trans r (Related.cast _ y)))))

/-- The element of `T` of an element of a value of a family, in the value of the family of `T`. -/
noncomputable def toAt {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hB : ℓ' ≤ n) (B : KripkeFamily (core T.C n) A ℓ') (a : ((core T.C n).S p).El A)
    (y : (T.C.S p.down).El (codeT P A hA)) (r : Related (T.C.S p.down) (elT P A hA a) y)
    (b : ((core T.C n).S p).El (B.at a)) : (T.C.S p.down).El ((famT P hA hB B).at y) :=
  (T.C.S p.down).cast (at_codeT P hA hB B a y r) (elT P (B.at a) hB b)

/-- The element of a value of a family of an element of the value of the family of `T`. -/
noncomputable def ofAt {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hB : ℓ' ≤ n) (B : KripkeFamily (core T.C n) A ℓ') (a : ((core T.C n).S p).El A)
    (y : (T.C.S p.down).El (codeT P A hA)) (r : Related (T.C.S p.down) (elT P A hA a) y)
    (z : (T.C.S p.down).El ((famT P hA hB B).at y)) : ((core T.C n).S p).El (B.at a) :=
  elT' P (B.at a) hB ((T.C.S p.down).cast (((T.C.S p.down).codeEq_equiv ℓ').symm (at_codeT P hA hB B a y r)) z)

theorem toAt_related {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hB : ℓ' ≤ n) (B : KripkeFamily (core T.C n) A ℓ') (a : ((core T.C n).S p).El A)
    (y : (T.C.S p.down).El (codeT P A hA)) (r : Related (T.C.S p.down) (elT P A hA a) y)
    (b : ((core T.C n).S p).El (B.at a)) :
    Related (T.C.S p.down) (toAt P hA hB B a y r b) (elT P (B.at a) hB b) :=
  Related.symm (Related.cast _ _)

theorem elT_ofAt {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hB : ℓ' ≤ n) (B : KripkeFamily (core T.C n) A ℓ') (a : ((core T.C n).S p).El A)
    (y : (T.C.S p.down).El (codeT P A hA)) (r : Related (T.C.S p.down) (elT P A hA a) y)
    (z : (T.C.S p.down).El ((famT P hA hB B).at y)) :
    Related (T.C.S p.down) (elT P (B.at a) hB (ofAt P hA hB B a y r z)) z :=
  Related.trans (Related.of_eqv (elT_elT' P _ hB _)) (Related.symm (Related.cast _ _))

/-- **The sums of the step at a level from `1` to `n`**: those of the model below. -/
noncomputable def lowSig {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) (h₂ : ℓ'' ≤ n) :
    SigAt (core T.C n) ℓ ℓ' ℓ'' where
  sig := fun {_} A B =>
    ofCodeT (T.sig.sig e (codeT P A (sig_left_le e h₂)) (famT P (sig_left_le e h₂) (sig_right_le e h₂) B)) h₂
  pair := fun {_ A B} a b => ofElT P h₂ (T.sig.pair e (elT P A (sig_left_le e h₂) a)
    (toAt P (sig_left_le e h₂) (sig_right_le e h₂) B a _ (Related.refl _) b))
  fst := fun {_ A _} x => elT' P A (sig_left_le e h₂) (T.sig.fst e (toElT P h₂ x))
  snd := fun {_ A B} x => ofAt P (sig_left_le e h₂) (sig_right_le e h₂) B _ _
    (Related.of_eqv (elT_elT' P A (sig_left_le e h₂) _)) (T.sig.snd e (toElT P h₂ x))
  sig_along := fun {_ q} h {A A₁ _ _} cA cB =>
    (((core T.C n).S q).codeEq_equiv ℓ'').trans (ofCodeT_res P h _ h₂)
      (ofCodeT_congr P h₂ (T.sig.sig_along h e ((codeAlong_iff P h A A₁ (sig_left_le e h₂)).mp cA)
        (famT_along P h (sig_left_le e h₂) (sig_right_le e h₂) cB)))
  pair_along := fun {_ _} h {A A₁ B B₁} cA cB a b a₁ b₁ ra rb =>
    ofElT_along P h h₂ _ _ (T.sig.pair_along h e ((codeAlong_iff P h A A₁ (sig_left_le e h₂)).mp cA)
      (famT_along P h (sig_left_le e h₂) (sig_right_le e h₂) cB) _ _ _ _
      ((elAlong_iff P h (sig_left_le e h₂) a a₁).mp ra)
      (Related.trans (T.C.resEl_related h (toAt_related P (sig_left_le e h₂) (sig_right_le e h₂) B a _ _ b))
        (Related.trans ((elAlong_iff P h (sig_right_le e h₂) b b₁).mp rb)
          (Related.symm (toAt_related P (sig_left_le e h₂) (sig_right_le e h₂) B₁ a₁ _ _ b₁)))))
  fst_along := fun {_ _} h {A A₁ _ _} cA cB x x₁ r =>
    elT'_along P h (sig_left_le e h₂) _ _
      (T.sig.fst_along h e ((codeAlong_iff P h A A₁ (sig_left_le e h₂)).mp cA)
        (famT_along P h (sig_left_le e h₂) (sig_right_le e h₂) cB) _ _ (toElT_along P h h₂ x x₁ r))
  snd_along := fun {_ _} h {A A₁ _ _} cA cB x x₁ r =>
    elT'_along P h (sig_right_le e h₂) _ _
      (Related.trans (T.C.resEl_related h (Related.symm (Related.cast _ _)))
        (Related.trans
          (T.sig.snd_along h e ((codeAlong_iff P h A A₁ (sig_left_le e h₂)).mp cA)
            (famT_along P h (sig_left_le e h₂) (sig_right_le e h₂) cB) _ _ (toElT_along P h h₂ x x₁ r))
          (Related.cast _ _)))
  fst_pair := fun {_ A _} _ _ =>
    Related.eqv ((elT_related_iff P (sig_left_le e h₂) _ _).mpr
      (Related.trans (Related.of_eqv (elT_elT' P A (sig_left_le e h₂) _))
        (Related.trans (T.sig.fst_congr e (Related.of_eqv (toElT_ofElT P h₂ _)))
          (Related.of_eqv (T.sig.fst_pair e _ _)))))
  snd_pair := fun {_ _ B} a b =>
    (elT_related_iff P (sig_right_le e h₂) _ _).mpr
      (Related.trans (elT_ofAt P (sig_left_le e h₂) (sig_right_le e h₂) B _ _ _ _)
        (Related.trans (T.sig.snd_congr e (Related.of_eqv (toElT_ofElT P h₂ _)))
          (Related.trans (T.sig.snd_pair e _ _)
            (toAt_related P (sig_left_le e h₂) (sig_right_le e h₂) B a _ _ b))))
  pair_eta := fun {_ A B} x =>
    Related.eqv ((elT_related_iff P h₂ _ _).mpr
      (Related.trans (elT_ofElT P h₂ _)
        (Related.trans
          (T.sig.pair_congr e (Related.of_eqv (elT_elT' P A (sig_left_le e h₂) _))
            (Related.trans (toAt_related P (sig_left_le e h₂) (sig_right_le e h₂) B _ _ _ _)
              (elT_ofAt P (sig_left_le e h₂) (sig_right_le e h₂) B _ _ _ _)))
          (Related.trans (Related.of_eqv (T.sig.pair_eta e (toElT P h₂ x))) (toElT_related P h₂ x)))))

end Low

/-! ## The dependent sums of the step -/

/-- The sums of the step at fixed levels, by the kind of the level of the sum. -/
noncomputable def sigAt (T : FullFormers.{u + 1, u + 1} False K₁ n) (P : PropSieve T.C) {ℓ ℓ' ℓ'' : Nat}
    (e : ℓ'' = max 1 (max ℓ ℓ')) : SigAt (core T.C n) ℓ ℓ' ℓ'' :=
  match lvl n ℓ'' with
  | .direct h => directSig T.C n e h
  | .low _ h₂ => lowSig P e h₂

/-- **The dependent sums of the step from `n` universes to `n + 1`.** -/
noncomputable def towerSig (T : FullFormers.{u + 1, u + 1} False K₁ n) (P : PropSieve T.C) :
    FullSig (Tower.core T.C n) where
  sig := fun {_ _ _ _} e A B => (sigAt T P e).sig A B
  pair := fun {_ _ _ _} e {_ _} a b => (sigAt T P e).pair a b
  fst := fun {_ _ _ _} e {_ _} x => (sigAt T P e).fst x
  snd := fun {_ _ _ _} e {_ _} x => (sigAt T P e).snd x
  sig_along := fun {_ _} h {_ _ _} e {_ _ _ _} cA cB => (sigAt T P e).sig_along h cA cB
  pair_along := fun {_ _} h {_ _ _} e {_ _ _ _} cA cB a b a₁ b₁ ra rb =>
    (sigAt T P e).pair_along h cA cB a b a₁ b₁ ra rb
  fst_along := fun {_ _} h {_ _ _} e {_ _ _ _} cA cB x x₁ r => (sigAt T P e).fst_along h cA cB x x₁ r
  snd_along := fun {_ _} h {_ _ _} e {_ _ _ _} cA cB x x₁ r => (sigAt T P e).snd_along h cA cB x x₁ r
  fst_pair := fun {_ _ _ _} e {_ _} a b => (sigAt T P e).fst_pair a b
  snd_pair := fun {_ _ _ _} e {_ _} a b => (sigAt T P e).snd_pair a b
  pair_eta := fun {_ _ _ _} e {_ _} x => (sigAt T P e).pair_eta x

end Tower

end SheafModel
