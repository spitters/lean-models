/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.TypeTheory.Syntax

/-!
# Why sums and unit types have levels at least `1`

The nine rules of `Der` for sums and the unit type have the premise `1 ≤ l`. (A tenth, `sumRecAnn`, only changes annotations
of a case analysis that its premise contains.)

**Without the premise the theory is inconsistent.** A sum of level `0` is a proposition, so proof irrelevance identifies
its two injections, and the case analysis into the natural numbers gives `0 ≡ 1`. `LevelZero.DerFrom k` is a copy of the
fifteen rules of `Der` that this argument uses, with the premise `k ≤ l` in the six rules of sums:

* `LevelZero.DerFrom.toDer`: for `k = 1` the rules are rules of `Der`;
* `LevelZero.zeroEqOne`, `LevelZero.falseProof`: for `k = 0` they derive `0 ≡ 1 : ℕ` and a closed term of `0 = 1`.

**With the premise, no sum and no unit type of level `0` occurs in a derivable judgement**, in either side or in the type:
`Der.posLevels`. (The rules do not ask that the types of a context are types, so such a sum may occur in the context, for a
variable that no term uses.) In particular the formation rule cannot be replaced at level `0` by the other rules
(`Der.not_sum_zero`, `Der.not_unit_zero`), and a term of a sum or of a unit type has a type of level at least `1`
(`Der.one_le_of_sum`, `Der.one_le_of_unit`).

The premise is in all nine rules and not in the formation rules alone, because the rules for the injections, for `star`
and for the computation have no premise which says that the sum or the unit type is a type: with `1 ≤ l` in the
formation rules only, `star` of level `0` would have the type `unit 0`, which would not be a type. In `sumRecDF` and
`unitEta` the premise follows from the other premises (`Der.one_le_of_sum`, `Der.one_le_of_unit`); it is there so that
a proof by recursion on the derivation has it at hand.
-/

set_option autoImplicit false

namespace TypeTheory

/-! ## The rules without the premise -/

namespace LevelZero

/-- The fifteen rules of `Der` that the derivation of `0 ≡ 1` uses, with the premise `k ≤ l` in the rules of sums, where
`Der` has `1 ≤ l`. -/
inductive DerFrom (k : Nat) : {n : Nat} → Ctx n → Tm n → Tm n → Tm n → Type
  | symm {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : DerFrom k Γ e₁ e₂ t) : DerFrom k Γ e₂ e₁ t
  | trans {n : Nat} {Γ : Ctx n} {e₁ e₂ e₃ t : Tm n} (d₁ : DerFrom k Γ e₁ e₂ t) (d₂ : DerFrom k Γ e₂ e₃ t) :
      DerFrom k Γ e₁ e₃ t
  | defeqDF {n : Nat} {Γ : Ctx n} (l : Nat) {e₁ e₂ t₁ t₂ : Tm n} (dt : DerFrom k Γ t₁ t₂ (.sort l))
      (d : DerFrom k Γ e₁ e₂ t₁) : DerFrom k Γ e₁ e₂ t₂
  | proofIrrel {n : Nat} {Γ : Ctx n} {p h₁ h₂ : Tm n} (dp : DerFrom k Γ p p (.sort 0))
      (d₁ : DerFrom k Γ h₁ h₁ p) (d₂ : DerFrom k Γ h₂ h₂ p) : DerFrom k Γ h₁ h₂ p
  | eqDF {n : Nat} {Γ : Ctx n} (l : Nat) {A₁ A₂ a₁ a₂ b₁ b₂ : Tm n} (dA : DerFrom k Γ A₁ A₂ (.sort l))
      (da : DerFrom k Γ a₁ a₂ A₁) (db : DerFrom k Γ b₁ b₂ A₁) :
      DerFrom k Γ (.eq l A₁ a₁ b₁) (.eq l A₂ a₂ b₂) (.sort 0)
  | reflDF {n : Nat} {Γ : Ctx n} (l : Nat) {A₁ A₂ a₁ a₂ : Tm n} (dA : DerFrom k Γ A₁ A₂ (.sort l))
      (da : DerFrom k Γ a₁ a₂ A₁) : DerFrom k Γ (.refl l A₁ a₁) (.refl l A₂ a₂) (.eq l A₁ a₁ a₁)
  | natDF {n : Nat} {Γ : Ctx n} : DerFrom k Γ .nat .nat (.sort 1)
  | zeroDF {n : Nat} {Γ : Ctx n} : DerFrom k Γ .zero .zero .nat
  | succDF {n : Nat} {Γ : Ctx n} {e₁ e₂ : Tm n} (d : DerFrom k Γ e₁ e₂ .nat) :
      DerFrom k Γ (.succ e₁) (.succ e₂) .nat
  | sumDF {n : Nat} {Γ : Ctx n} (l : Nat) (hl : k ≤ l) {A₁ A₂ B₁ B₂ : Tm n} (dA : DerFrom k Γ A₁ A₂ (.sort l))
      (dB : DerFrom k Γ B₁ B₂ (.sort l)) : DerFrom k Γ (.sum l A₁ B₁) (.sum l A₂ B₂) (.sort l)
  | inlDF {n : Nat} {Γ : Ctx n} (l : Nat) (hl : k ≤ l) {A₁ A₂ B₁ B₂ a₁ a₂ : Tm n}
      (dA : DerFrom k Γ A₁ A₂ (.sort l)) (dB : DerFrom k Γ B₁ B₂ (.sort l)) (da : DerFrom k Γ a₁ a₂ A₁) :
      DerFrom k Γ (.inl l A₁ B₁ a₁) (.inl l A₂ B₂ a₂) (.sum l A₁ B₁)
  | inrDF {n : Nat} {Γ : Ctx n} (l : Nat) (hl : k ≤ l) {A₁ A₂ B₁ B₂ b₁ b₂ : Tm n}
      (dA : DerFrom k Γ A₁ A₂ (.sort l)) (dB : DerFrom k Γ B₁ B₂ (.sort l)) (db : DerFrom k Γ b₁ b₂ B₁) :
      DerFrom k Γ (.inr l A₁ B₁ b₁) (.inr l A₂ B₂ b₂) (.sum l A₁ B₁)
  | sumRecDF {n : Nat} {Γ : Ctx n} (l l' : Nat) (hl : k ≤ l) {A B e₁ e₂ : Tm n}
      {C₁ C₂ c₁ c₁' c₂ c₂' : Tm (n + 1)}
      (dA : DerFrom k Γ A A (.sort l)) (dB : DerFrom k Γ B B (.sort l))
      (dC : DerFrom k (Γ.snoc (.sum l A B)) C₁ C₂ (.sort l'))
      (dc₁ : DerFrom k (Γ.snoc A) c₁ c₁' (Tm.instInl l A B C₁))
      (dc₂ : DerFrom k (Γ.snoc B) c₂ c₂' (Tm.instInr l A B C₁)) (de : DerFrom k Γ e₁ e₂ (.sum l A B)) :
      DerFrom k Γ (.sumRec l l' A B C₁ c₁ c₂ e₁) (.sumRec l l' A B C₂ c₁' c₂' e₂) (C₁.inst e₁)
  | iotaInl {n : Nat} {Γ : Ctx n} (l l' : Nat) (hl : k ≤ l) {A B a : Tm n} {C c₁ c₂ : Tm (n + 1)}
      (dA : DerFrom k Γ A A (.sort l)) (dB : DerFrom k Γ B B (.sort l))
      (dC : DerFrom k (Γ.snoc (.sum l A B)) C C (.sort l'))
      (dc₁ : DerFrom k (Γ.snoc A) c₁ c₁ (Tm.instInl l A B C))
      (dc₂ : DerFrom k (Γ.snoc B) c₂ c₂ (Tm.instInr l A B C)) (da : DerFrom k Γ a a A) :
      DerFrom k Γ (.sumRec l l' A B C c₁ c₂ (.inl l A B a)) (c₁.inst a) (C.inst (.inl l A B a))
  | iotaInr {n : Nat} {Γ : Ctx n} (l l' : Nat) (hl : k ≤ l) {A B b : Tm n} {C c₁ c₂ : Tm (n + 1)}
      (dA : DerFrom k Γ A A (.sort l)) (dB : DerFrom k Γ B B (.sort l))
      (dC : DerFrom k (Γ.snoc (.sum l A B)) C C (.sort l'))
      (dc₁ : DerFrom k (Γ.snoc A) c₁ c₁ (Tm.instInl l A B C))
      (dc₂ : DerFrom k (Γ.snoc B) c₂ c₂ (Tm.instInr l A B C)) (db : DerFrom k Γ b b B) :
      DerFrom k Γ (.sumRec l l' A B C c₁ c₂ (.inr l A B b)) (c₂.inst b) (C.inst (.inr l A B b))

/-- **With the premise `1 ≤ l` the rules are rules of `Der`**: the copy differs from `Der` in this premise only. -/
def DerFrom.toDer : {n : Nat} → {Γ : Ctx n} → {e₁ e₂ t : Tm n} → DerFrom 1 Γ e₁ e₂ t → Der Γ e₁ e₂ t
  | _, _, _, _, _, .symm d => .symm d.toDer
  | _, _, _, _, _, .trans d₁ d₂ => .trans d₁.toDer d₂.toDer
  | _, _, _, _, _, .defeqDF l dt d => .defeqDF l dt.toDer d.toDer
  | _, _, _, _, _, .proofIrrel dp d₁ d₂ => .proofIrrel dp.toDer d₁.toDer d₂.toDer
  | _, _, _, _, _, .eqDF l dA da db => .eqDF l dA.toDer da.toDer db.toDer
  | _, _, _, _, _, .reflDF l dA da => .reflDF l dA.toDer da.toDer
  | _, _, _, _, _, .natDF => .natDF
  | _, _, _, _, _, .zeroDF => .zeroDF
  | _, _, _, _, _, .succDF d => .succDF d.toDer
  | _, _, _, _, _, .sumDF l hl dA dB => .sumDF l hl dA.toDer dB.toDer
  | _, _, _, _, _, .inlDF l hl dA dB da => .inlDF l hl dA.toDer dB.toDer da.toDer
  | _, _, _, _, _, .inrDF l hl dA dB db => .inrDF l hl dA.toDer dB.toDer db.toDer
  | _, _, _, _, _, .sumRecDF l l' hl dA dB dC dc₁ dc₂ de =>
      .sumRecDF l l' hl dA.toDer dB.toDer dC.toDer dc₁.toDer dc₂.toDer de.toDer
  | _, _, _, _, _, .iotaInl l l' hl dA dB dC dc₁ dc₂ da =>
      .iotaInl l l' hl dA.toDer dB.toDer dC.toDer dc₁.toDer dc₂.toDer da.toDer
  | _, _, _, _, _, .iotaInr l l' hl dA dB dC dc₁ dc₂ db =>
      .iotaInr l l' hl dA.toDer dB.toDer dC.toDer dc₁.toDer dc₂.toDer db.toDer

/-- The proposition `0 = 0`. -/
abbrev A0 : Tm 0 := .eq 1 .nat .zero .zero

def dA0 : DerFrom 0 Ctx.nil A0 A0 (.sort 0) := .eqDF 1 .natDF .zeroDF .zeroDF

/-- Its proof. -/
abbrev a0 : Tm 0 := .refl 1 .nat .zero

def da0 : DerFrom 0 Ctx.nil a0 a0 A0 := .reflDF 1 .natDF .zeroDF

/-- The sum of level `0` of `0 = 0` with itself. -/
abbrev S0 : Tm 0 := .sum 0 A0 A0

def dS0 : DerFrom 0 Ctx.nil S0 S0 (.sort 0) := .sumDF 0 (Nat.le_refl 0) dA0 dA0

/-- The two injections into a sum of level `0` are equal, by proof irrelevance. -/
def dIrr : DerFrom 0 Ctx.nil (.inl 0 A0 A0 a0) (.inr 0 A0 A0 a0) S0 :=
  .proofIrrel dS0 (.inlDF 0 (Nat.le_refl 0) dA0 dA0 da0) (.inrDF 0 (Nat.le_refl 0) dA0 dA0 da0)

def dC : DerFrom 0 (Ctx.nil.snoc S0) .nat .nat (.sort 1) := .natDF

def dc1 : DerFrom 0 (Ctx.nil.snoc A0) .zero .zero (Tm.instInl 0 A0 A0 .nat) := .zeroDF

def dc2 : DerFrom 0 (Ctx.nil.snoc A0) (.succ .zero) (.succ .zero) (Tm.instInr 0 A0 A0 .nat) := .succDF .zeroDF

/-- **`0 ≡ 1 : ℕ` without the premise**, from a sum of level `0`. -/
def zeroEqOne : DerFrom 0 Ctx.nil .zero (.succ .zero) .nat :=
  .trans (.symm (.iotaInl 0 1 (Nat.le_refl 0) dA0 dA0 dC dc1 dc2 da0))
    (.trans (.sumRecDF 0 1 (Nat.le_refl 0) dA0 dA0 dC dc1 dc2 dIrr)
      (.iotaInr 0 1 (Nat.le_refl 0) dA0 dA0 dC dc1 dc2 da0))

/-- **A closed term of `0 = 1` without the premise.** -/
def falseProof : DerFrom 0 Ctx.nil a0 a0 (.eq 1 .nat .zero (.succ .zero)) :=
  .defeqDF 0 (.eqDF 1 .natDF .zeroDF zeroEqOne) da0

/-- Consistency fails without the premise. -/
theorem not_consistent : ¬ ∀ {e : Tm 0} (_ : DerFrom 0 Ctx.nil e e (.eq 1 .nat .zero (.succ .zero))), False :=
  fun H => H falseProof

/-- Without the premise derivably equal numerals need not be equal. -/
theorem not_numerals : ¬ ∀ {k k' : Nat} (_ : DerFrom 0 Ctx.nil (numeral k) (numeral k') .nat), k = k' :=
  fun H => Nat.noConfusion (H (k := 0) (k' := 1) zeroEqOne)

end LevelZero

/-! ## No sum and no unit type of level `0` in a derivable judgement -/

/-- The levels of the sums, the unit types and their terms in a term are at least `1`. -/
def Tm.posLevels : {n : Nat} → Tm n → Bool
  | _, .var _ => true
  | _, .sort _ => true
  | _, .pi _ _ A B => A.posLevels && B.posLevels
  | _, .lam _ _ A B b => A.posLevels && B.posLevels && b.posLevels
  | _, .app _ _ A B f a => A.posLevels && B.posLevels && f.posLevels && a.posLevels
  | _, .nat => true
  | _, .zero => true
  | _, .succ e => e.posLevels
  | _, .natRec _ C z s e => C.posLevels && z.posLevels && s.posLevels && e.posLevels
  | _, .letE A v b => A.posLevels && v.posLevels && b.posLevels
  | _, .eq _ A a b => A.posLevels && a.posLevels && b.posLevels
  | _, .refl _ A a => A.posLevels && a.posLevels
  | _, .eqRec _ _ A a C r b p =>
      A.posLevels && a.posLevels && C.posLevels && r.posLevels && b.posLevels && p.posLevels
  | _, .sig _ _ A B => A.posLevels && B.posLevels
  | _, .pair _ _ A B a b => A.posLevels && B.posLevels && a.posLevels && b.posLevels
  | _, .fst _ _ A B p => A.posLevels && B.posLevels && p.posLevels
  | _, .snd _ _ A B p => A.posLevels && B.posLevels && p.posLevels
  | _, .quot _ A r => A.posLevels && r.posLevels
  | _, .quotMk _ A r a => A.posLevels && r.posLevels && a.posLevels
  | _, .quotSound _ A r a b p => A.posLevels && r.posLevels && a.posLevels && b.posLevels && p.posLevels
  | _, .quotLift _ _ A r B f h q =>
      A.posLevels && r.posLevels && B.posLevels && f.posLevels && h.posLevels && q.posLevels
  | _, .quotInd _ A r β h q => A.posLevels && r.posLevels && β.posLevels && h.posLevels && q.posLevels
  | _, .sum l A B => Nat.ble 1 l && A.posLevels && B.posLevels
  | _, .inl l A B a => Nat.ble 1 l && A.posLevels && B.posLevels && a.posLevels
  | _, .inr l A B b => Nat.ble 1 l && A.posLevels && B.posLevels && b.posLevels
  | _, .sumRec l _ A B C c₁ c₂ e =>
      Nat.ble 1 l && A.posLevels && B.posLevels && C.posLevels && c₁.posLevels && c₂.posLevels && e.posLevels
  | _, .unit l => Nat.ble 1 l
  | _, .star l => Nat.ble 1 l

/-- Conjunctions of equal truth values are equal. -/
private theorem andC {a a' b b' : Bool} (h : a = a') (k : b = b') : (a && b) = (a' && b') := by rw [h, k]

@[inherit_doc] local infixl:35 " ⋏ " => andC

/-- A conjunction is true when both sides are. -/
private theorem andI {a b : Bool} (h : a = true) (k : b = true) : (a && b) = true := by rw [h, k]; rfl

@[inherit_doc] local infixl:35 " ⩓ " => andI

/-- Renaming does not change levels. -/
theorem Tm.posLevels_ren : {n m : Nat} → (r : Fin n → Fin m) → (e : Tm n) → (e.ren r).posLevels = e.posLevels
  | _, _, _, .var _ => rfl
  | _, _, _, .sort _ => rfl
  | _, _, _, .pi _ _ A B => posLevels_ren _ A ⋏ posLevels_ren _ B
  | _, _, _, .lam _ _ A B b => posLevels_ren _ A ⋏ posLevels_ren _ B ⋏ posLevels_ren _ b
  | _, _, _, .app _ _ A B f a => posLevels_ren _ A ⋏ posLevels_ren _ B ⋏ posLevels_ren _ f ⋏ posLevels_ren _ a
  | _, _, _, .nat => rfl
  | _, _, _, .zero => rfl
  | _, _, _, .succ e => posLevels_ren _ e
  | _, _, _, .natRec _ C z s e => posLevels_ren _ C ⋏ posLevels_ren _ z ⋏ posLevels_ren _ s ⋏ posLevels_ren _ e
  | _, _, _, .letE A v b => posLevels_ren _ A ⋏ posLevels_ren _ v ⋏ posLevels_ren _ b
  | _, _, _, .eq _ A a b => posLevels_ren _ A ⋏ posLevels_ren _ a ⋏ posLevels_ren _ b
  | _, _, _, .refl _ A a => posLevels_ren _ A ⋏ posLevels_ren _ a
  | _, _, _, .eqRec _ _ A a C r b p =>
      posLevels_ren _ A ⋏ posLevels_ren _ a ⋏ posLevels_ren _ C ⋏ posLevels_ren _ r ⋏ posLevels_ren _ b ⋏
        posLevels_ren _ p
  | _, _, _, .sig _ _ A B => posLevels_ren _ A ⋏ posLevels_ren _ B
  | _, _, _, .pair _ _ A B a b => posLevels_ren _ A ⋏ posLevels_ren _ B ⋏ posLevels_ren _ a ⋏ posLevels_ren _ b
  | _, _, _, .fst _ _ A B p => posLevels_ren _ A ⋏ posLevels_ren _ B ⋏ posLevels_ren _ p
  | _, _, _, .snd _ _ A B p => posLevels_ren _ A ⋏ posLevels_ren _ B ⋏ posLevels_ren _ p
  | _, _, _, .quot _ A r => posLevels_ren _ A ⋏ posLevels_ren _ r
  | _, _, _, .quotMk _ A r a => posLevels_ren _ A ⋏ posLevels_ren _ r ⋏ posLevels_ren _ a
  | _, _, _, .quotSound _ A r a b p =>
      posLevels_ren _ A ⋏ posLevels_ren _ r ⋏ posLevels_ren _ a ⋏ posLevels_ren _ b ⋏ posLevels_ren _ p
  | _, _, _, .quotLift _ _ A r B f h q =>
      posLevels_ren _ A ⋏ posLevels_ren _ r ⋏ posLevels_ren _ B ⋏ posLevels_ren _ f ⋏ posLevels_ren _ h ⋏
        posLevels_ren _ q
  | _, _, _, .quotInd _ A r β h q =>
      posLevels_ren _ A ⋏ posLevels_ren _ r ⋏ posLevels_ren _ β ⋏ posLevels_ren _ h ⋏ posLevels_ren _ q
  | _, _, _, .sum _ A B => rfl ⋏ posLevels_ren _ A ⋏ posLevels_ren _ B
  | _, _, _, .inl _ A B a => rfl ⋏ posLevels_ren _ A ⋏ posLevels_ren _ B ⋏ posLevels_ren _ a
  | _, _, _, .inr _ A B b => rfl ⋏ posLevels_ren _ A ⋏ posLevels_ren _ B ⋏ posLevels_ren _ b
  | _, _, _, .sumRec _ _ A B C c₁ c₂ e =>
      rfl ⋏ posLevels_ren _ A ⋏ posLevels_ren _ B ⋏ posLevels_ren _ C ⋏ posLevels_ren _ c₁ ⋏ posLevels_ren _ c₂ ⋏
        posLevels_ren _ e
  | _, _, _, .unit _ => rfl
  | _, _, _, .star _ => rfl

/-- The images of a substitution have levels at least `1`. -/
abbrev PosSubst {n m : Nat} (σ : Fin n → Tm m) : Prop := ∀ i, (σ i).posLevels = true

/-- An extension of a substitution. -/
theorem PosSubst.cons {n m : Nat} {a : Tm m} {σ : Fin n → Tm m} (ha : a.posLevels = true) (h : PosSubst σ) :
    PosSubst (fcases (α := fun _ => Tm m) a σ)
  | ⟨0, _⟩ => ha
  | ⟨k + 1, hk⟩ => h ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- The lift of a substitution under a binder. -/
theorem PosSubst.lift {n m : Nat} {σ : Fin n → Tm m} (h : PosSubst σ) : PosSubst (Tm.liftS σ) :=
  .cons rfl (fun i => (Tm.posLevels_ren Fin.succ (σ i)).trans (h i))

/-- Substitution of terms with levels at least `1` does not change whether the levels are at least `1`. -/
theorem Tm.posLevels_subst : {n m : Nat} → {σ : Fin n → Tm m} → PosSubst σ → (e : Tm n) →
    (e.subst σ).posLevels = e.posLevels
  | _, _, _, h, .var i => h i
  | _, _, _, _, .sort _ => rfl
  | _, _, _, h, .pi _ _ A B => posLevels_subst h A ⋏ posLevels_subst h.lift B
  | _, _, _, h, .lam _ _ A B b => posLevels_subst h A ⋏ posLevels_subst h.lift B ⋏ posLevels_subst h.lift b
  | _, _, _, h, .app _ _ A B f a =>
      posLevels_subst h A ⋏ posLevels_subst h.lift B ⋏ posLevels_subst h f ⋏ posLevels_subst h a
  | _, _, _, _, .nat => rfl
  | _, _, _, _, .zero => rfl
  | _, _, _, h, .succ e => posLevels_subst h e
  | _, _, _, h, .natRec _ C z s e =>
      posLevels_subst h.lift C ⋏ posLevels_subst h z ⋏ posLevels_subst h.lift.lift s ⋏ posLevels_subst h e
  | _, _, _, h, .letE A v b => posLevels_subst h A ⋏ posLevels_subst h v ⋏ posLevels_subst h.lift b
  | _, _, _, h, .eq _ A a b => posLevels_subst h A ⋏ posLevels_subst h a ⋏ posLevels_subst h b
  | _, _, _, h, .refl _ A a => posLevels_subst h A ⋏ posLevels_subst h a
  | _, _, _, h, .eqRec _ _ A a C r b p =>
      posLevels_subst h A ⋏ posLevels_subst h a ⋏ posLevels_subst h.lift.lift C ⋏ posLevels_subst h r ⋏
        posLevels_subst h b ⋏ posLevels_subst h p
  | _, _, _, h, .sig _ _ A B => posLevels_subst h A ⋏ posLevels_subst h.lift B
  | _, _, _, h, .pair _ _ A B a b =>
      posLevels_subst h A ⋏ posLevels_subst h.lift B ⋏ posLevels_subst h a ⋏ posLevels_subst h b
  | _, _, _, h, .fst _ _ A B p => posLevels_subst h A ⋏ posLevels_subst h.lift B ⋏ posLevels_subst h p
  | _, _, _, h, .snd _ _ A B p => posLevels_subst h A ⋏ posLevels_subst h.lift B ⋏ posLevels_subst h p
  | _, _, _, h, .quot _ A r => posLevels_subst h A ⋏ posLevels_subst h r
  | _, _, _, h, .quotMk _ A r a => posLevels_subst h A ⋏ posLevels_subst h r ⋏ posLevels_subst h a
  | _, _, _, h, .quotSound _ A r a b p =>
      posLevels_subst h A ⋏ posLevels_subst h r ⋏ posLevels_subst h a ⋏ posLevels_subst h b ⋏ posLevels_subst h p
  | _, _, _, h, .quotLift _ _ A r B f k q =>
      posLevels_subst h A ⋏ posLevels_subst h r ⋏ posLevels_subst h B ⋏ posLevels_subst h f ⋏ posLevels_subst h k ⋏
        posLevels_subst h q
  | _, _, _, h, .quotInd _ A r β k q =>
      posLevels_subst h A ⋏ posLevels_subst h r ⋏ posLevels_subst h.lift β ⋏ posLevels_subst h k ⋏
        posLevels_subst h q
  | _, _, _, h, .sum _ A B => rfl ⋏ posLevels_subst h A ⋏ posLevels_subst h B
  | _, _, _, h, .inl _ A B a => rfl ⋏ posLevels_subst h A ⋏ posLevels_subst h B ⋏ posLevels_subst h a
  | _, _, _, h, .inr _ A B b => rfl ⋏ posLevels_subst h A ⋏ posLevels_subst h B ⋏ posLevels_subst h b
  | _, _, _, h, .sumRec _ _ A B C c₁ c₂ e =>
      rfl ⋏ posLevels_subst h A ⋏ posLevels_subst h B ⋏ posLevels_subst h.lift C ⋏ posLevels_subst h.lift c₁ ⋏
        posLevels_subst h.lift c₂ ⋏ posLevels_subst h e
  | _, _, _, _, .unit _ => rfl
  | _, _, _, _, .star _ => rfl

/-- The instance of a term at a term with levels at least `1`. -/
private theorem pos_inst {n : Nat} {b : Tm (n + 1)} {a : Tm n} (hb : b.posLevels = true) (ha : a.posLevels = true) :
    (b.inst a).posLevels = true :=
  (Tm.posLevels_subst (.cons ha (fun _ => rfl)) b).trans hb

/-- The converse: the levels of a term from those of an instance. -/
private theorem pos_of_inst {n : Nat} {b : Tm (n + 1)} {a : Tm n} (h : (b.inst a).posLevels = true)
    (ha : a.posLevels = true) : b.posLevels = true :=
  (Tm.posLevels_subst (.cons ha (fun _ => rfl)) b).symm.trans h

/-- The instance of a term at two terms with levels at least `1`. -/
private theorem pos_inst2 {n : Nat} {x : Tm (n + 2)} {a b : Tm n} (hx : x.posLevels = true)
    (ha : a.posLevels = true) (hb : b.posLevels = true) : (x.inst2 a b).posLevels = true :=
  (Tm.posLevels_subst (.cons hb (.cons ha (fun _ => rfl))) x).trans hx

/-- The levels of a weakened term. -/
private theorem pos_ren {n m : Nat} {r : Fin n → Fin m} {x : Tm n} (h : x.posLevels = true) :
    (x.ren r).posLevels = true :=
  (Tm.posLevels_ren r x).trans h

/-- The levels of the subjects and of the type of a judgement are at least `1`. -/
private abbrev Pos3 {n : Nat} (e₁ e₂ t : Tm n) : Prop :=
  e₁.posLevels = true ∧ e₂.posLevels = true ∧ t.posLevels = true

/-- **In a derivable judgement every sum and every unit type has a level at least `1`**, in both sides and in the
type. -/
theorem Der.posLevels : {n : Nat} → {Γ : Ctx n} → {e₁ e₂ t : Tm n} → Der Γ e₁ e₂ t →
    e₁.posLevels = true ∧ e₂.posLevels = true ∧ t.posLevels = true
  | _, _, _, _, _, .var _ _ d => ⟨rfl, rfl, d.posLevels.1⟩
  | _, _, _, _, _, .symm d => have h := d.posLevels; ⟨h.2.1, h.1, h.2.2⟩
  | _, _, _, _, _, .trans d₁ d₂ => ⟨d₁.posLevels.1, d₂.posLevels.2.1, d₁.posLevels.2.2⟩
  | _, _, _, _, _, .sortDF _ => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, .piDF _ _ dA dB _ =>
      have A := dA.posLevels; have B := dB.posLevels; ⟨A.1 ⩓ B.1, A.2.1 ⩓ B.2.1, rfl⟩
  | _, _, _, _, _, .lamDF _ _ dA dB _ db _ =>
      have A := dA.posLevels; have B := dB.posLevels; have b := db.posLevels
      ⟨A.1 ⩓ B.1 ⩓ b.1, A.2.1 ⩓ B.1 ⩓ b.2.1, A.1 ⩓ B.1⟩
  | _, _, _, _, _, .appDF _ _ dA dB df da =>
      have A := dA.posLevels; have B := dB.posLevels; have f := df.posLevels; have a := da.posLevels
      ⟨A.1 ⩓ B.1 ⩓ f.1 ⩓ a.1, A.1 ⩓ B.1 ⩓ f.2.1 ⩓ a.2.1, pos_inst B.1 a.1⟩
  | _, _, _, _, _, .defeqDF _ dt d => ⟨d.posLevels.1, d.posLevels.2.1, dt.posLevels.2.1⟩
  | _, _, _, _, _, .beta _ _ dA dB db da =>
      have A := dA.posLevels; have B := dB.posLevels; have b := db.posLevels; have a := da.posLevels
      ⟨A.1 ⩓ B.1 ⩓ (A.1 ⩓ B.1 ⩓ b.1) ⩓ a.1, pos_inst b.1 a.1, pos_inst B.1 a.1⟩
  | _, _, _, _, _, .eta _ _ dA dB df =>
      have A := dA.posLevels; have B := dB.posLevels; have f := df.posLevels
      ⟨A.1 ⩓ B.1 ⩓ (pos_ren A.1 ⩓ pos_ren B.1 ⩓ pos_ren f.1 ⩓ rfl), f.1, A.1 ⩓ B.1⟩
  | _, _, _, _, _, .proofIrrel dp d₁ d₂ => ⟨d₁.posLevels.1, d₂.posLevels.1, dp.posLevels.1⟩
  | _, _, _, _, _, .zeta _ _ dA dv dr db =>
      have v := dv.posLevels; have b := db.posLevels
      ⟨dA.posLevels.1 ⩓ v.1 ⩓ pos_of_inst b.1 v.1, b.1, dr.posLevels.1⟩
  | _, _, _, _, _, .eqDF _ dA da db =>
      have A := dA.posLevels; have a := da.posLevels; have b := db.posLevels
      ⟨A.1 ⩓ a.1 ⩓ b.1, A.2.1 ⩓ a.2.1 ⩓ b.2.1, rfl⟩
  | _, _, _, _, _, .reflDF _ dA da =>
      have A := dA.posLevels; have a := da.posLevels; ⟨A.1 ⩓ a.1, A.2.1 ⩓ a.2.1, A.1 ⩓ a.1 ⩓ a.1⟩
  | _, _, _, _, _, .eqRecDF _ _ dA da dC dr db dp =>
      have A := dA.posLevels; have a := da.posLevels; have C := dC.posLevels
      have r := dr.posLevels; have b := db.posLevels; have p := dp.posLevels
      ⟨A.1 ⩓ a.1 ⩓ C.1 ⩓ r.1 ⩓ b.1 ⩓ p.1, A.1 ⩓ a.1 ⩓ C.2.1 ⩓ r.2.1 ⩓ b.2.1 ⩓ p.2.1, pos_inst2 C.1 b.1 p.1⟩
  | _, _, _, _, _, .eqIota _ _ dA da dC dr =>
      have A := dA.posLevels; have a := da.posLevels; have C := dC.posLevels; have r := dr.posLevels
      ⟨A.1 ⩓ a.1 ⩓ C.1 ⩓ r.1 ⩓ a.1 ⩓ (A.1 ⩓ a.1), r.1, r.2.2⟩
  | _, _, _, _, _, .sigDF _ _ dA dB _ =>
      have A := dA.posLevels; have B := dB.posLevels; ⟨A.1 ⩓ B.1, A.2.1 ⩓ B.2.1, rfl⟩
  | _, _, _, _, _, .pairDF _ _ dA dB da db =>
      have A := dA.posLevels; have B := dB.posLevels; have a := da.posLevels; have b := db.posLevels
      ⟨A.1 ⩓ B.1 ⩓ a.1 ⩓ b.1, A.1 ⩓ B.1 ⩓ a.2.1 ⩓ b.2.1, A.1 ⩓ B.1⟩
  | _, _, _, _, _, .fstDF _ _ dA dB dp =>
      have A := dA.posLevels; have B := dB.posLevels; have p := dp.posLevels
      ⟨A.1 ⩓ B.1 ⩓ p.1, A.1 ⩓ B.1 ⩓ p.2.1, A.1⟩
  | _, _, _, _, _, .sndDF _ _ dA dB dp =>
      have A := dA.posLevels; have B := dB.posLevels; have p := dp.posLevels
      ⟨A.1 ⩓ B.1 ⩓ p.1, A.1 ⩓ B.1 ⩓ p.2.1, pos_inst B.1 (A.1 ⩓ B.1 ⩓ p.1)⟩
  | _, _, _, _, _, .fstBeta _ _ dA dB da db =>
      have A := dA.posLevels; have B := dB.posLevels; have a := da.posLevels; have b := db.posLevels
      ⟨A.1 ⩓ B.1 ⩓ (A.1 ⩓ B.1 ⩓ a.1 ⩓ b.1), a.1, A.1⟩
  | _, _, _, _, _, .sndBeta _ _ dA dB da db =>
      have A := dA.posLevels; have B := dB.posLevels; have a := da.posLevels; have b := db.posLevels
      ⟨A.1 ⩓ B.1 ⩓ (A.1 ⩓ B.1 ⩓ a.1 ⩓ b.1), b.1, b.2.2⟩
  | _, _, _, _, _, .sigEta _ _ dA dB dp =>
      have A := dA.posLevels; have B := dB.posLevels; have p := dp.posLevels
      ⟨A.1 ⩓ B.1 ⩓ (A.1 ⩓ B.1 ⩓ p.1) ⩓ (A.1 ⩓ B.1 ⩓ p.1), p.1, A.1 ⩓ B.1⟩
  | _, _, _, _, _, .quotDF _ dA dr =>
      have A := dA.posLevels; have r := dr.posLevels; ⟨A.1 ⩓ r.1, A.2.1 ⩓ r.2.1, rfl⟩
  | _, _, _, _, _, .quotMkDF _ dA dr da =>
      have A := dA.posLevels; have r := dr.posLevels; have a := da.posLevels
      ⟨A.1 ⩓ r.1 ⩓ a.1, A.2.1 ⩓ r.2.1 ⩓ a.2.1, A.1 ⩓ r.1⟩
  | _, _, _, _, _, .quotSoundDF _ dA dr da db dp =>
      have A := dA.posLevels; have r := dr.posLevels; have a := da.posLevels
      have b := db.posLevels; have p := dp.posLevels
      ⟨A.1 ⩓ r.1 ⩓ a.1 ⩓ b.1 ⩓ p.1, A.1 ⩓ r.1 ⩓ a.1 ⩓ b.1 ⩓ p.1,
        (A.1 ⩓ r.1) ⩓ (A.1 ⩓ r.1 ⩓ a.1) ⩓ (A.1 ⩓ r.1 ⩓ b.1)⟩
  | _, _, _, _, _, .quotLiftDF _ _ dA dr dB df dh dq =>
      have A := dA.posLevels; have r := dr.posLevels; have B := dB.posLevels
      have f := df.posLevels; have h := dh.posLevels; have q := dq.posLevels
      ⟨A.1 ⩓ r.1 ⩓ B.1 ⩓ f.1 ⩓ h.1 ⩓ q.1, A.2.1 ⩓ r.2.1 ⩓ B.2.1 ⩓ f.2.1 ⩓ h.1 ⩓ q.2.1, B.1⟩
  | _, _, _, _, _, .quotIndDF _ dA dr dβ dh dq =>
      have A := dA.posLevels; have r := dr.posLevels; have β := dβ.posLevels
      have h := dh.posLevels; have q := dq.posLevels
      ⟨A.1 ⩓ r.1 ⩓ β.1 ⩓ h.1 ⩓ q.1, A.1 ⩓ r.1 ⩓ β.1 ⩓ h.1 ⩓ q.1, pos_inst β.1 q.1⟩
  | _, _, _, _, _, .quotLiftIota _ _ dA dr dB df dh da =>
      have A := dA.posLevels; have r := dr.posLevels; have B := dB.posLevels
      have f := df.posLevels; have h := dh.posLevels; have a := da.posLevels
      ⟨A.1 ⩓ r.1 ⩓ B.1 ⩓ f.1 ⩓ h.1 ⩓ (A.1 ⩓ r.1 ⩓ a.1), A.1 ⩓ pos_ren B.1 ⩓ f.1 ⩓ a.1, B.1⟩
  | _, _, _, _, _, .natDF => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, .zeroDF => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, .succDF d => ⟨d.posLevels.1, d.posLevels.2.1, rfl⟩
  | _, _, _, _, _, .recDF _ dC dz ds de =>
      have C := dC.posLevels; have z := dz.posLevels; have s := ds.posLevels; have e := de.posLevels
      ⟨C.1 ⩓ z.1 ⩓ s.1 ⩓ e.1, C.2.1 ⩓ z.2.1 ⩓ s.2.1 ⩓ e.2.1, pos_inst C.1 e.1⟩
  | _, _, _, _, _, .iotaZero _ dC dz ds =>
      have z := dz.posLevels; ⟨dC.posLevels.1 ⩓ z.1 ⩓ ds.posLevels.1 ⩓ rfl, z.1, z.2.2⟩
  | _, _, _, _, _, .iotaSucc _ dC dz ds de =>
      have C := dC.posLevels; have z := dz.posLevels; have s := ds.posLevels; have e := de.posLevels
      ⟨C.1 ⩓ z.1 ⩓ s.1 ⩓ e.1, pos_inst2 s.1 e.1 (C.1 ⩓ z.1 ⩓ s.1 ⩓ e.1), pos_inst (a := .succ _) C.1 e.1⟩
  | _, _, _, _, _, .sumDF _ hl dA dB =>
      have l := Nat.ble_eq_true_of_le hl; have A := dA.posLevels; have B := dB.posLevels
      ⟨l ⩓ A.1 ⩓ B.1, l ⩓ A.2.1 ⩓ B.2.1, rfl⟩
  | _, _, _, _, _, .inlDF _ hl dA dB da =>
      have l := Nat.ble_eq_true_of_le hl; have A := dA.posLevels; have B := dB.posLevels; have a := da.posLevels
      ⟨l ⩓ A.1 ⩓ B.1 ⩓ a.1, l ⩓ A.2.1 ⩓ B.2.1 ⩓ a.2.1, l ⩓ A.1 ⩓ B.1⟩
  | _, _, _, _, _, .inrDF _ hl dA dB db =>
      have l := Nat.ble_eq_true_of_le hl; have A := dA.posLevels; have B := dB.posLevels; have b := db.posLevels
      ⟨l ⩓ A.1 ⩓ B.1 ⩓ b.1, l ⩓ A.2.1 ⩓ B.2.1 ⩓ b.2.1, l ⩓ A.1 ⩓ B.1⟩
  | _, _, _, _, _, .sumRecDF _ _ hl dA dB dC dc₁ dc₂ de =>
      have l := Nat.ble_eq_true_of_le hl; have A := dA.posLevels; have B := dB.posLevels
      have C := dC.posLevels; have c₁ := dc₁.posLevels; have c₂ := dc₂.posLevels; have e := de.posLevels
      ⟨l ⩓ A.1 ⩓ B.1 ⩓ C.1 ⩓ c₁.1 ⩓ c₂.1 ⩓ e.1, l ⩓ A.1 ⩓ B.1 ⩓ C.2.1 ⩓ c₁.2.1 ⩓ c₂.2.1 ⩓ e.2.1,
        pos_inst C.1 e.1⟩
  | _, _, _, _, _, .iotaInl _ _ hl dA dB dC dc₁ dc₂ da =>
      have l := Nat.ble_eq_true_of_le hl; have A := dA.posLevels; have B := dB.posLevels
      have C := dC.posLevels; have c₁ := dc₁.posLevels; have a := da.posLevels
      have i := l ⩓ A.1 ⩓ B.1 ⩓ a.1
      ⟨l ⩓ A.1 ⩓ B.1 ⩓ C.1 ⩓ c₁.1 ⩓ dc₂.posLevels.1 ⩓ i, pos_inst c₁.1 a.1, pos_inst (a := .inl _ _ _ _) C.1 i⟩
  | _, _, _, _, _, .iotaInr _ _ hl dA dB dC dc₁ dc₂ db =>
      have l := Nat.ble_eq_true_of_le hl; have A := dA.posLevels; have B := dB.posLevels
      have C := dC.posLevels; have c₂ := dc₂.posLevels; have b := db.posLevels
      have i := l ⩓ A.1 ⩓ B.1 ⩓ b.1
      ⟨l ⩓ A.1 ⩓ B.1 ⩓ C.1 ⩓ dc₁.posLevels.1 ⩓ c₂.1 ⩓ i, pos_inst c₂.1 b.1, pos_inst (a := .inr _ _ _ _) C.1 i⟩
  | _, _, _, _, _, .unitDF _ hl => have l := Nat.ble_eq_true_of_le hl; ⟨l, l, rfl⟩
  | _, _, _, _, _, .starDF _ hl => have l := Nat.ble_eq_true_of_le hl; ⟨l, l, l⟩
  | _, _, _, _, _, .unitEta _ hl d => have l := Nat.ble_eq_true_of_le hl; ⟨d.posLevels.1, l, l⟩
  | _, _, _, _, _, .appAnn _ _ dA dB d =>
      have h := d.posLevels
      ⟨h.1, dA.posLevels.2.1 ⩓ dB.posLevels.2.1 ⩓ band_right (band_left h.2.1) ⩓ band_right h.2.1, h.2.2⟩
  | _, _, _, _, _, .lamAnn _ _ dA dB d =>
      have h := d.posLevels; ⟨h.1, dA.posLevels.2.1 ⩓ dB.posLevels.2.1 ⩓ band_right h.2.1, h.2.2⟩
  | _, _, _, _, _, .sumRecAnn _ _ dA dB d =>
      have h := d.posLevels
      have e := band_right h.2.1; have h₂ := band_left h.2.1
      have c₂ := band_right h₂; have h₁ := band_left h₂
      have c₁ := band_right h₁; have h₀ := band_left h₁
      have C := band_right h₀; have l := band_left (band_left (band_left h₀))
      ⟨h.1, l ⩓ dA.posLevels.2.1 ⩓ dB.posLevels.2.1 ⩓ C ⩓ c₁ ⩓ c₂ ⩓ e, h.2.2⟩
  | _, _, _, _, _, .annCoh _ _ _ dx dy => ⟨dx.posLevels.1, dy.posLevels.1, dx.posLevels.2.2⟩
  | _, _, _, _, _, .annCohSig _ _ _ dx dy => ⟨dx.posLevels.1, dy.posLevels.1, dx.posLevels.2.2⟩
  | _, _, _, _, _, .annCohQ _ _ _ dx dy => ⟨dx.posLevels.1, dy.posLevels.1, dx.posLevels.2.2⟩
  | _, _, _, _, _, .wkDF _ _ d => have h := d.posLevels; ⟨pos_ren h.1, pos_ren h.2.1, pos_ren h.2.2⟩
  | _, _, _, _, _, .instDF da d =>
      have a := da.posLevels.1; have h := d.posLevels; ⟨pos_inst h.1 a, pos_inst h.2.1 a, pos_inst h.2.2 a⟩
  | _, _, _, _, _, .ctxConv _ _ d => d.posLevels
  | _, _, _, _, _, .substDF _ dσ d =>
      have hσ : PosSubst _ := fun i => (dσ i).posLevels.1
      have h := d.posLevels
      ⟨(Tm.posLevels_subst hσ _).trans h.1, (Tm.posLevels_subst hσ _).trans h.2.1,
        (Tm.posLevels_subst hσ _).trans h.2.2⟩

/-- A term of a sum has a sum of level at least `1`. -/
theorem Der.one_le_of_sum {n : Nat} {Γ : Ctx n} {e₁ e₂ A B : Tm n} {l : Nat} (d : Der Γ e₁ e₂ (.sum l A B)) :
    1 ≤ l :=
  Nat.le_of_ble_eq_true (band_left (band_left d.posLevels.2.2))

/-- A term of a unit type has a unit type of level at least `1`. -/
theorem Der.one_le_of_unit {n : Nat} {Γ : Ctx n} {e₁ e₂ : Tm n} {l : Nat} (d : Der Γ e₁ e₂ (.unit l)) : 1 ≤ l :=
  Nat.le_of_ble_eq_true d.posLevels.2.2

/-- **A sum of level `0` is not a type**, and not a term of any type, in any context. -/
theorem Der.not_sum_zero {n : Nat} {Γ : Ctx n} {A B e t : Tm n} (d : Der Γ (.sum 0 A B) e t) : False :=
  Bool.false_ne_true (band_left (band_left d.posLevels.1))

/-- **The unit type of level `0` is not a type**, and not a term of any type, in any context. -/
theorem Der.not_unit_zero {n : Nat} {Γ : Ctx n} {e t : Tm n} (d : Der Γ (.unit 0) e t) : False :=
  Bool.false_ne_true d.posLevels.1

/-- info: 'TypeTheory.LevelZero.DerFrom.toDer' does not depend on any axioms -/
#guard_msgs in
#print axioms TypeTheory.LevelZero.DerFrom.toDer

/-- info: 'TypeTheory.LevelZero.falseProof' does not depend on any axioms -/
#guard_msgs in
#print axioms TypeTheory.LevelZero.falseProof

/-- info: 'TypeTheory.Der.posLevels' does not depend on any axioms -/
#guard_msgs in
#print axioms TypeTheory.Der.posLevels

/-- info: 'TypeTheory.Der.one_le_of_sum' does not depend on any axioms -/
#guard_msgs in
#print axioms TypeTheory.Der.one_le_of_sum

/-- info: 'TypeTheory.Der.one_le_of_unit' does not depend on any axioms -/
#guard_msgs in
#print axioms TypeTheory.Der.one_le_of_unit

/-- info: 'TypeTheory.Der.not_sum_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms TypeTheory.Der.not_sum_zero

/-- info: 'TypeTheory.Der.not_unit_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms TypeTheory.Der.not_unit_zero

end TypeTheory
