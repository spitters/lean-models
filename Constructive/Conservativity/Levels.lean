/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Universes.Validity

/-!
# The levels of the products in a bounded derivation

A derivation with `Der.Bounded N` has only products whose two levels `l` satisfy `l + 2 < N`. This file shows that this
holds for all terms of the judgement, and also for the types of the variables that occur.

* `Tm.LowPi N P e`: the products in `e` have levels `l + 2 < N`, and the variables of `e` satisfy `P`. It is stable
  under renaming and substitution.
* `Ctx.LowVar N Γ`: the variables of `Γ` whose types have only such products.
* `Der.lowPi_of_bounded`: in a derivation with `Bounded N`, both sides and the type satisfy `LowPi N (LowVar N Γ)`.
* `choice_top_not_derivable`: **the type of `choice` at `Sort u` has a derivation with `Bounded (k + 2)` only if
  `u + 1 < k`**, and a variable of this type does not occur if `k ≤ u + 1` (`choice_top_var_not_typed`).
-/

set_option autoImplicit false

namespace TypeTheory

/-- The predicate on `n + 1` variables that holds at the new variable and is `P` at the others. -/
def consTrue {n : Nat} (P : Fin n → Prop) : Fin (n + 1) → Prop := fcases (α := fun _ => Prop) True P

/-- All levels `l` on products satisfy `l + 2 < N`, and only variables with `P` occur. -/
def Tm.LowPi (N : Nat) : {n : Nat} → (Fin n → Prop) → Tm n → Prop
  | _, P, .var i => P i
  | _, _, .sort _ => True
  | _, P, .pi l₁ l₂ A B => (l₁ + 2 < N ∧ l₂ + 2 < N) ∧ LowPi N P A ∧ LowPi N (consTrue P) B
  | _, P, .lam _ _ A B b => LowPi N P A ∧ LowPi N (consTrue P) B ∧ LowPi N (consTrue P) b
  | _, P, .app _ _ A B f a => LowPi N P A ∧ LowPi N (consTrue P) B ∧ LowPi N P f ∧ LowPi N P a
  | _, _, .nat => True
  | _, _, .zero => True
  | _, P, .succ e => LowPi N P e
  | _, P, .natRec _ C z s e => LowPi N (consTrue P) C ∧ LowPi N P z ∧ LowPi N (consTrue (consTrue P)) s ∧ LowPi N P e
  | _, P, .letE A v b => LowPi N P A ∧ LowPi N P v ∧ LowPi N (consTrue P) b
  | _, P, .eq _ A a b => LowPi N P A ∧ LowPi N P a ∧ LowPi N P b
  | _, P, .refl _ A a => LowPi N P A ∧ LowPi N P a
  | _, P, .eqRec _ _ A a C r b p =>
      LowPi N P A ∧ LowPi N P a ∧ LowPi N (consTrue (consTrue P)) C ∧ LowPi N P r ∧ LowPi N P b ∧ LowPi N P p
  | _, P, .sig _ _ A B => LowPi N P A ∧ LowPi N (consTrue P) B
  | _, P, .pair _ _ A B a b => LowPi N P A ∧ LowPi N (consTrue P) B ∧ LowPi N P a ∧ LowPi N P b
  | _, P, .fst _ _ A B p => LowPi N P A ∧ LowPi N (consTrue P) B ∧ LowPi N P p
  | _, P, .snd _ _ A B p => LowPi N P A ∧ LowPi N (consTrue P) B ∧ LowPi N P p
  | _, P, .quot _ A r => LowPi N P A ∧ LowPi N P r
  | _, P, .quotMk _ A r a => LowPi N P A ∧ LowPi N P r ∧ LowPi N P a
  | _, P, .quotSound _ A r a b p => LowPi N P A ∧ LowPi N P r ∧ LowPi N P a ∧ LowPi N P b ∧ LowPi N P p
  | _, P, .quotLift _ _ A r B f h q =>
      LowPi N P A ∧ LowPi N P r ∧ LowPi N P B ∧ LowPi N P f ∧ LowPi N P h ∧ LowPi N P q
  | _, P, .quotInd _ A r β h q =>
      LowPi N P A ∧ LowPi N P r ∧ LowPi N (consTrue P) β ∧ LowPi N P h ∧ LowPi N P q
  | _, P, .sum _ A B => LowPi N P A ∧ LowPi N P B
  | _, P, .inl _ A B a => LowPi N P A ∧ LowPi N P B ∧ LowPi N P a
  | _, P, .inr _ A B a => LowPi N P A ∧ LowPi N P B ∧ LowPi N P a
  | _, P, .sumRec _ _ A B C c₁ c₂ e =>
      LowPi N P A ∧ LowPi N P B ∧ LowPi N (consTrue P) C ∧ LowPi N (consTrue P) c₁ ∧ LowPi N (consTrue P) c₂ ∧
        LowPi N P e
  | _, _, .unit _ => True
  | _, _, .star _ => True

theorem consTrue_mono {n : Nat} {P Q : Fin n → Prop} (h : ∀ i, P i → Q i) : ∀ i, consTrue P i → consTrue Q i :=
  fcases (α := fun i => consTrue P i → consTrue Q i) (fun _ => trivial) h

theorem Tm.LowPi.mono {N n : Nat} (e : Tm n) :
    ∀ {P Q : Fin n → Prop}, (∀ i, P i → Q i) → e.LowPi N P → e.LowPi N Q := by
  induction e with
  | var i => intro P Q h; exact h i
  | _ =>
    intro P Q h
    have h1 := consTrue_mono h
    have h2 := consTrue_mono h1
    simp only [LowPi]
    repeat' first
      | exact id
      | refine And.imp ?_ ?_
      | (intro H; solve_by_elim)

theorem consTrue_liftR {n m : Nat} (r : Fin n → Fin m) (Q : Fin m → Prop) :
    (fun i => consTrue Q (Tm.liftR r i)) = consTrue (fun i => Q (r i)) :=
  funext (fcases (α := fun i => consTrue Q (Tm.liftR r i) = consTrue (fun i => Q (r i)) i) rfl fun _ => rfl)

theorem Tm.lowPi_ren {N n : Nat} (e : Tm n) : ∀ {m : Nat} (r : Fin n → Fin m) (Q : Fin m → Prop),
    (e.ren r).LowPi N Q = e.LowPi N (fun i => Q (r i)) := by
  induction e with
  | _ => intro m r Q; simp only [Tm.ren, LowPi, consTrue_liftR, *]

theorem consTrue_liftS {N n m : Nat} (σ : Fin n → Tm m) (Q : Fin m → Prop) :
    (fun i => (Tm.liftS σ i).LowPi N (consTrue Q)) = consTrue (fun i => (σ i).LowPi N Q) :=
  funext (fcases (α := fun i => (Tm.liftS σ i).LowPi N (consTrue Q) = consTrue (fun i => (σ i).LowPi N Q) i) rfl
    fun i => Tm.lowPi_ren (σ i) Fin.succ (consTrue Q))

theorem Tm.lowPi_subst {N n : Nat} (e : Tm n) : ∀ {m : Nat} (σ : Fin n → Tm m) (Q : Fin m → Prop),
    (e.subst σ).LowPi N Q = e.LowPi N (fun i => (σ i).LowPi N Q) := by
  induction e with
  | _ => intro m σ Q; simp only [Tm.subst, LowPi, consTrue_liftS, *]

/-- The variables whose types have bounded products. -/
def Ctx.LowVar (N : Nat) {n : Nat} (Γ : Ctx n) : Fin n → Prop := fun i => (Γ.get i).LowPi N (fun _ => True)

theorem Ctx.lowVar_succ {N n : Nat} (Γ : Ctx n) (A : Tm n) (i : Fin n) :
    (Γ.snoc A).LowVar N i.succ = Γ.LowVar N i :=
  Tm.lowPi_ren (Γ.get i) Fin.succ (fun _ => True)

theorem Ctx.lowVar_fz {N n : Nat} (Γ : Ctx n) (A : Tm n) : (Γ.snoc A).LowVar N fz = A.LowPi N (fun _ => True) :=
  Tm.lowPi_ren A Fin.succ (fun _ => True)

theorem Tm.LowPi.true {N n : Nat} {P : Fin n → Prop} {A : Tm n} (h : A.LowPi N P) : A.LowPi N (fun _ => True) :=
  h.mono A (fun _ _ => trivial)

theorem Tm.LowPi.ofSnoc {N n : Nat} {Γ : Ctx n} {A : Tm n} {e : Tm (n + 1)} (h : e.LowPi N ((Γ.snoc A).LowVar N)) :
    e.LowPi N (consTrue (Γ.LowVar N)) :=
  h.mono e (fcases (α := fun i => (Γ.snoc A).LowVar N i → consTrue (Γ.LowVar N) i) (fun _ => trivial)
    fun i h => (Γ.lowVar_succ A i).mp h)

theorem Tm.LowPi.ofSnoc₂ {N n : Nat} {Γ : Ctx n} {A : Tm n} {B : Tm (n + 1)} {e : Tm (n + 2)}
    (h : e.LowPi N (((Γ.snoc A).snoc B).LowVar N)) : e.LowPi N (consTrue (consTrue (Γ.LowVar N))) :=
  h.ofSnoc.mono e (consTrue_mono (fcases (α := fun i => (Γ.snoc A).LowVar N i → consTrue (Γ.LowVar N) i)
    (fun _ => trivial) fun i h => (Γ.lowVar_succ A i).mp h))

theorem Tm.LowPi.wk {N n : Nat} {P : Fin n → Prop} {e : Tm n} (h : e.LowPi N P) : e.wk.LowPi N (consTrue P) :=
  (Tm.lowPi_ren e Fin.succ (consTrue P)).mpr h

theorem Tm.LowPi.wkR {N n : Nat} {P : Fin n → Prop} {e : Tm (n + 1)} (h : e.LowPi N (consTrue P)) :
    (e.ren (Tm.liftR Fin.succ)).LowPi N (consTrue (consTrue P)) :=
  (Tm.lowPi_ren e _ _).mpr (h.mono e
    (fcases (α := fun i => consTrue P i → consTrue (consTrue P) (Tm.liftR Fin.succ i))
      (fun _ => trivial) fun _ h => h))

theorem Tm.LowPi.inst {N n : Nat} {P : Fin n → Prop} {e : Tm (n + 1)} {a : Tm n} (h : e.LowPi N (consTrue P))
    (ha : a.LowPi N P) : (e.inst a).LowPi N P :=
  (Tm.lowPi_subst e _ P).mpr (h.mono e
    (fcases (α := fun i => consTrue P i → (fcases (α := fun _ => Tm n) a .var i).LowPi N P)
      (fun _ => ha) fun _ h => h))

theorem Tm.LowPi.of_inst {N n : Nat} {P : Fin n → Prop} {e : Tm (n + 1)} {a : Tm n} (h : (e.inst a).LowPi N P) :
    e.LowPi N (consTrue P) :=
  ((Tm.lowPi_subst e _ P).mp h).mono e
    (fcases (α := fun i => (fcases (α := fun _ => Tm n) a .var i).LowPi N P → consTrue P i)
      (fun _ => trivial) fun _ h => h)

theorem Tm.LowPi.inst2 {N n : Nat} {P : Fin n → Prop} {e : Tm (n + 2)} {a b : Tm n}
    (h : e.LowPi N (consTrue (consTrue P))) (ha : a.LowPi N P) (hb : b.LowPi N P) : (e.inst2 a b).LowPi N P :=
  (Tm.lowPi_subst e _ P).mpr (h.mono e
    (fcases (α := fun i => consTrue (consTrue P) i →
        (fcases (α := fun _ => Tm n) b (fcases (α := fun _ => Tm n) a .var) i).LowPi N P)
      (fun _ => hb)
      (fcases (α := fun i => consTrue P i → (fcases (α := fun _ => Tm n) a .var i).LowPi N P)
        (fun _ => ha) fun _ h => h)))

open Tm in
/-- **In a derivation with `Bounded N` all products have levels `l + 2 < N`, in both sides and in the type, and no
variable occurs whose type has a product of a higher level.** -/
theorem Der.lowPi_of_bounded {N : Nat} {n : Nat} {Γ : Ctx n} {x y t : Tm n} (d : Der Γ x y t) : d.Bounded N →
    x.LowPi N (Γ.LowVar N) ∧ y.LowPi N (Γ.LowVar N) ∧ t.LowPi N (Γ.LowVar N) := by
  induction d with
  | var i l d ih => intro hd; have h := (ih hd.2).1; exact ⟨h.true, h.true, h⟩
  | symm d ih => intro hd; have h := ih hd; exact ⟨h.2.1, h.1, h.2.2⟩
  | trans _ _ i1 i2 => intro hd; exact ⟨(i1 hd.1).1, (i2 hd.2).2.1, (i1 hd.1).2.2⟩
  | sortDF l => intro _; exact ⟨trivial, trivial, trivial⟩
  | piDF l₁ l₂ _ _ _ iA iB _ =>
    rintro ⟨h1, h2, a, b, _⟩
    have A := iA a; have B := iB b
    exact ⟨⟨⟨h1, h2⟩, A.1, B.1.ofSnoc⟩, ⟨⟨h1, h2⟩, A.2.1, B.2.1.ofSnoc⟩, trivial⟩
  | lamDF l₁ l₂ _ _ _ _ _ iA iB _ ib _ =>
    rintro ⟨h1, h2, a, b, _, c, _⟩
    have A := iA a; have B := iB b; have C := ib c
    exact ⟨⟨A.1, B.1.ofSnoc, C.1.ofSnoc⟩, ⟨A.2.1, B.1.ofSnoc, C.2.1.ofSnoc⟩, ⟨h1, h2⟩, A.1, B.1.ofSnoc⟩
  | appDF l₁ l₂ _ _ _ _ iA iB jf ia =>
    rintro ⟨_, _, a, b, f, c⟩
    have A := iA a; have B := (iB b).1.ofSnoc; have F := jf f; have C := ia c
    exact ⟨⟨A.1, B, F.1, C.1⟩, ⟨A.1, B, F.2.1, C.2.1⟩, B.inst C.1⟩
  | defeqDF l _ _ i1 i2 => rintro ⟨_, a, b⟩; exact ⟨(i2 b).1, (i2 b).2.1, (i1 a).2.1⟩
  | beta l₁ l₂ _ _ _ _ iA iB ib ia =>
    rintro ⟨_, _, a, b, c, d⟩
    have A := (iA a).1; have B := (iB b).1.ofSnoc; have C := (ib c).1.ofSnoc; have D := (ia d).1
    exact ⟨⟨A, B, ⟨A, B, C⟩, D⟩, C.inst D, B.inst D⟩
  | eta l₁ l₂ _ _ _ iA iB jf =>
    rintro ⟨h1, h2, a, b, f⟩
    have A := (iA a).1; have B := (iB b).1.ofSnoc; have F := (jf f).1
    exact ⟨⟨A, B, A.wk, B.wkR, F.wk, trivial⟩, F, ⟨h1, h2⟩, A, B⟩
  | proofIrrel _ _ _ ip i1 i2 => rintro ⟨_, p, a, b⟩; exact ⟨(i1 a).1, (i2 b).1, (ip p).1⟩
  | zeta l₁ l₂ _ _ _ _ iA iv ir ib =>
    rintro ⟨_, _, a, v, r, b⟩
    exact ⟨⟨(iA a).1, (iv v).1, (ib b).1.of_inst⟩, (ib b).1, (ir r).1⟩
  | eqDF l _ _ _ iA ia ib =>
    rintro ⟨_, a, b, c⟩
    exact ⟨⟨(iA a).1, (ia b).1, (ib c).1⟩, ⟨(iA a).2.1, (ia b).2.1, (ib c).2.1⟩, trivial⟩
  | reflDF l _ _ iA ia =>
    rintro ⟨_, a, b⟩
    exact ⟨⟨(iA a).1, (ia b).1⟩, ⟨(iA a).2.1, (ia b).2.1⟩, (iA a).1, (ia b).1, (ia b).1⟩
  | eqRecDF l₁ l _ _ _ _ _ _ iA ia iC ir ib ip =>
    rintro ⟨_, _, a, b, c, r, e, p⟩
    have A := iA a; have a := ia b; have C := iC c; have r := ir r; have b := ib e; have p := ip p
    exact ⟨⟨A.1, a.1, C.1.ofSnoc₂, r.1, b.1, p.1⟩, ⟨A.1, a.1, C.2.1.ofSnoc₂, r.2.1, b.2.1, p.2.1⟩,
      C.1.ofSnoc₂.inst2 b.1 p.1⟩
  | eqIota l₁ l _ _ _ _ iA ia iC ir =>
    rintro ⟨_, _, a, b, c, r⟩
    have A := iA a; have a := ia b; have C := iC c; have r := ir r
    exact ⟨⟨A.1, a.1, C.1.ofSnoc₂, r.1, a.1, A.1, a.1⟩, r.1, r.2.2⟩
  | sigDF l₁ l₂ _ _ _ iA iB _ =>
    rintro ⟨_, _, _, a, b, _⟩
    exact ⟨⟨(iA a).1, (iB b).1.ofSnoc⟩, ⟨(iA a).2.1, (iB b).2.1.ofSnoc⟩, trivial⟩
  | pairDF l₁ l₂ _ _ _ _ iA iB ia ib =>
    rintro ⟨_, _, _, a, b, c, e⟩
    have A := (iA a).1; have B := (iB b).1.ofSnoc; have a := ia c; have b := ib e
    exact ⟨⟨A, B, a.1, b.1⟩, ⟨A, B, a.2.1, b.2.1⟩, A, B⟩
  | fstDF l₁ l₂ _ _ _ iA iB ip =>
    rintro ⟨_, _, _, a, b, p⟩
    have A := (iA a).1; have B := (iB b).1.ofSnoc; have p := ip p
    exact ⟨⟨A, B, p.1⟩, ⟨A, B, p.2.1⟩, A⟩
  | sndDF l₁ l₂ _ _ _ iA iB ip =>
    rintro ⟨_, _, _, a, b, p⟩
    have A := (iA a).1; have B := (iB b).1.ofSnoc; have p := ip p
    exact ⟨⟨A, B, p.1⟩, ⟨A, B, p.2.1⟩, B.inst ⟨A, B, p.1⟩⟩
  | fstBeta l₁ l₂ _ _ _ _ iA iB ia ib =>
    rintro ⟨_, _, _, a, b, c, e⟩
    have A := (iA a).1; have B := (iB b).1.ofSnoc; have a := ia c; have b := ib e
    exact ⟨⟨A, B, A, B, a.1, b.1⟩, a.1, A⟩
  | sndBeta l₁ l₂ _ _ _ _ iA iB ia ib =>
    rintro ⟨_, _, _, a, b, c, e⟩
    have A := (iA a).1; have B := (iB b).1.ofSnoc; have a := ia c; have b := ib e
    exact ⟨⟨A, B, A, B, a.1, b.1⟩, b.1, b.2.2⟩
  | sigEta l₁ l₂ _ _ _ iA iB ip =>
    rintro ⟨_, _, _, a, b, p⟩
    have A := (iA a).1; have B := (iB b).1.ofSnoc; have p := (ip p).1
    exact ⟨⟨A, B, ⟨A, B, p⟩, A, B, p⟩, p, A, B⟩
  | quotDF l _ _ iA ir =>
    rintro ⟨_, _, a, r⟩
    exact ⟨⟨(iA a).1, (ir r).1⟩, ⟨(iA a).2.1, (ir r).2.1⟩, trivial⟩
  | quotMkDF l _ _ _ iA ir ia =>
    rintro ⟨_, _, a, r, b⟩
    exact ⟨⟨(iA a).1, (ir r).1, (ia b).1⟩, ⟨(iA a).2.1, (ir r).2.1, (ia b).2.1⟩, (iA a).1, (ir r).1⟩
  | quotSoundDF l _ _ _ _ _ iA ir ia ib ip =>
    rintro ⟨_, _, a, r, b, c, p⟩
    have A := (iA a).1; have r := (ir r).1; have a := (ia b).1; have b := (ib c).1; have p := (ip p).1
    exact ⟨⟨A, r, a, b, p⟩, ⟨A, r, a, b, p⟩, ⟨A, r⟩, ⟨A, r, a⟩, A, r, b⟩
  | quotLiftDF l l₂ _ _ _ _ _ _ iA ir iB jf ih iq =>
    rintro ⟨_, _, _, a, r, b, f, h, q⟩
    have A := iA a; have r := ir r; have B := iB b; have f := jf f; have h := ih h; have q := iq q
    exact ⟨⟨A.1, r.1, B.1, f.1, h.1, q.1⟩, ⟨A.2.1, r.2.1, B.2.1, f.2.1, h.1, q.2.1⟩, B.1⟩
  | quotIndDF l _ _ _ _ _ iA ir iβ ih iq =>
    rintro ⟨_, _, a, r, b, h, q⟩
    have A := (iA a).1; have r := (ir r).1; have B := (iβ b).1.ofSnoc; have h := (ih h).1; have q := (iq q).1
    exact ⟨⟨A, r, B, h, q⟩, ⟨A, r, B, h, q⟩, B.inst q⟩
  | quotLiftIota l l₂ _ _ _ _ _ _ iA ir iB jf ih ia =>
    rintro ⟨_, _, _, a, r, b, f, h, c⟩
    have A := (iA a).1; have r := (ir r).1; have B := (iB b).1; have f := (jf f).1; have h := (ih h).1
    have a := (ia c).1
    exact ⟨⟨A, r, B, f, h, A, r, a⟩, ⟨A, B.wk, f, a⟩, B⟩
  | natDF => intro _; exact ⟨trivial, trivial, trivial⟩
  | zeroDF => intro _; exact ⟨trivial, trivial, trivial⟩
  | succDF _ ih => rintro ⟨_, h⟩; exact ⟨(ih h).1, (ih h).2.1, trivial⟩
  | recDF l _ _ _ _ iC iz is ie =>
    rintro ⟨_, _, c, z, s, e⟩
    have C := iC c; have z := iz z; have s := is s; have e := ie e
    exact ⟨⟨C.1.ofSnoc, z.1, s.1.ofSnoc₂, e.1⟩, ⟨C.2.1.ofSnoc, z.2.1, s.2.1.ofSnoc₂, e.2.1⟩, C.1.ofSnoc.inst e.1⟩
  | iotaZero l _ _ _ iC iz is =>
    rintro ⟨_, _, c, z, s⟩
    have C := iC c; have z := iz z; have s := is s
    exact ⟨⟨C.1.ofSnoc, z.1, s.1.ofSnoc₂, trivial⟩, z.1, z.2.2⟩
  | iotaSucc l _ _ _ _ iC iz is ie =>
    rintro ⟨_, _, c, z, s, e⟩
    have C := (iC c).1.ofSnoc; have z := (iz z).1; have s := (is s).1.ofSnoc₂; have e := (ie e).1
    exact ⟨⟨C, z, s, e⟩, s.inst2 e ⟨C, z, s, e⟩, C.inst (a := .succ _) e⟩
  | sumDF l _ _ _ iA iB =>
    rintro ⟨_, a, b⟩
    exact ⟨⟨(iA a).1, (iB b).1⟩, ⟨(iA a).2.1, (iB b).2.1⟩, trivial⟩
  | inlDF l _ _ _ _ iA iB ia =>
    rintro ⟨_, a, b, c⟩
    exact ⟨⟨(iA a).1, (iB b).1, (ia c).1⟩, ⟨(iA a).2.1, (iB b).2.1, (ia c).2.1⟩, (iA a).1, (iB b).1⟩
  | inrDF l _ _ _ _ iA iB ia =>
    rintro ⟨_, a, b, c⟩
    exact ⟨⟨(iA a).1, (iB b).1, (ia c).1⟩, ⟨(iA a).2.1, (iB b).2.1, (ia c).2.1⟩, (iA a).1, (iB b).1⟩
  | sumRecDF l l' _ _ _ _ _ _ _ iA iB iC i1 i2 ie =>
    rintro ⟨_, _, a, b, c, d, f, e⟩
    have A := (iA a).1; have B := (iB b).1; have C := iC c; have c1 := i1 d; have c2 := i2 f; have e := ie e
    exact ⟨⟨A, B, C.1.ofSnoc, c1.1.ofSnoc, c2.1.ofSnoc, e.1⟩,
      ⟨A, B, C.2.1.ofSnoc, c1.2.1.ofSnoc, c2.2.1.ofSnoc, e.2.1⟩, C.1.ofSnoc.inst e.1⟩
  | iotaInl l l' _ _ _ _ _ _ _ iA iB iC i1 i2 ia =>
    rintro ⟨_, _, a, b, c, d, f, e⟩
    have A := (iA a).1; have B := (iB b).1; have C := (iC c).1.ofSnoc; have c1 := (i1 d).1.ofSnoc
    have c2 := (i2 f).1.ofSnoc; have e := (ia e).1
    exact ⟨⟨A, B, C, c1, c2, A, B, e⟩, c1.inst e, C.inst (a := .inl _ _ _ _) ⟨A, B, e⟩⟩
  | iotaInr l l' _ _ _ _ _ _ _ iA iB iC i1 i2 ia =>
    rintro ⟨_, _, a, b, c, d, f, e⟩
    have A := (iA a).1; have B := (iB b).1; have C := (iC c).1.ofSnoc; have c1 := (i1 d).1.ofSnoc
    have c2 := (i2 f).1.ofSnoc; have e := (ia e).1
    exact ⟨⟨A, B, C, c1, c2, A, B, e⟩, c2.inst e, C.inst (a := .inr _ _ _ _) ⟨A, B, e⟩⟩
  | unitDF l _ => intro _; exact ⟨trivial, trivial, trivial⟩
  | starDF l _ => intro _; exact ⟨trivial, trivial, trivial⟩
  | unitEta l _ _ ih => rintro ⟨_, h⟩; exact ⟨(ih h).1, trivial, trivial⟩
  | appAnn l₁ l₂ _ _ _ iA iB ih =>
    rintro ⟨_, _, a, b, h⟩
    have h := ih h
    exact ⟨h.1, ⟨(iA a).2.1, (iB b).2.1.ofSnoc, h.2.1.2.2⟩, h.2.2⟩
  | lamAnn l₁ l₂ _ _ _ iA iB ih =>
    rintro ⟨_, _, a, b, h⟩
    have h := ih h
    exact ⟨h.1, ⟨(iA a).2.1, (iB b).2.1.ofSnoc, h.2.1.2.2⟩, h.2.2⟩
  | sumRecAnn l l' _ _ _ iA iB ih =>
    rintro ⟨_, _, a, b, h⟩
    have h := ih h
    exact ⟨h.1, ⟨(iA a).2.1, (iB b).2.1, h.2.1.2.2⟩, h.2.2⟩
  | annCoh _ _ _ _ _ i1 i2 => rintro ⟨a, b⟩; exact ⟨(i1 a).1, (i2 b).1, (i1 a).2.2⟩
  | annCohSig _ _ _ _ _ i1 i2 => rintro ⟨a, b⟩; exact ⟨(i1 a).1, (i2 b).1, (i1 a).2.2⟩
  | annCohQ _ _ _ _ _ i1 i2 => rintro ⟨a, b⟩; exact ⟨(i1 a).1, (i2 b).1, (i1 a).2.2⟩
  | @wkDF n Γ l A x y t _ _ iA ih =>
    rintro ⟨_, _, h⟩
    have h := ih h
    have e : (fun i : Fin n => (Γ.snoc A).LowVar N i.succ) = Γ.LowVar N := funext (Γ.lowVar_succ A)
    refine ⟨(lowPi_ren x _ _).mpr ?_, (lowPi_ren y _ _).mpr ?_, (lowPi_ren t _ _).mpr ?_⟩
    · exact e ▸ h.1
    · exact e ▸ h.2.1
    · exact e ▸ h.2.2
  | instDF _ _ ia ih =>
    rintro ⟨a, h⟩
    have a := (ia a).1; have h := ih h
    exact ⟨h.1.ofSnoc.inst a, h.2.1.ofSnoc.inst a, h.2.2.ofSnoc.inst a⟩
  | @ctxConv n Γ l A₁ A₂ x y t _ _ iA ih =>
    rintro ⟨_, a, h⟩
    have A := (iA a).2.1; have h := ih h
    have e : ∀ i, (Γ.snoc A₁).LowVar N i → (Γ.snoc A₂).LowVar N i :=
      fcases (α := fun i => (Γ.snoc A₁).LowVar N i → (Γ.snoc A₂).LowVar N i)
        (fun _ => (Γ.lowVar_fz A₂).mpr A.true)
        fun i h => (Γ.lowVar_succ A₂ i).mpr ((Γ.lowVar_succ A₁ i).mp h)
    exact ⟨h.1.mono _ e, h.2.1.mono _ e, h.2.2.mono _ e⟩
  | @substDF n m Γ Δ σ x y t _ _ iσ ih =>
    rintro ⟨s, h⟩
    have h := ih h
    have e : ∀ i, Γ.LowVar N i → (σ i).LowPi N (Δ.LowVar N) := fun i _ => (iσ i (s i)).1
    exact ⟨(lowPi_subst _ _ _).mpr (h.1.mono _ e), (lowPi_subst _ _ _).mpr (h.2.1.mono _ e),
      (lowPi_subst _ _ _).mpr (h.2.2.mono _ e)⟩

/-- The type of `choice` at `Sort u` has bounded products only when `u + 1 < k`. -/
theorem lt_of_lowPi_choiceTy {k u n : Nat} {P : Fin n → Prop}
    (h : (wkClosed (choiceTy u) : Tm n).LowPi (k + 2) P) : u + 1 < k :=
  Nat.lt_of_add_lt_add_right h.1.1

/-- **The type of `choice` at `Sort u` with `k ≤ u + 1` has no derivation with `Bounded (k + 2)`**, in any context. -/
theorem choice_top_not_derivable {k u n : Nat} (hu : k ≤ u + 1) {Γ : Ctx n} {y t : Tm n}
    (d : Der Γ (wkClosed (choiceTy u)) y t) (hd : d.Bounded (k + 2)) : False :=
  absurd (lt_of_lowPi_choiceTy (d.lowPi_of_bounded hd).1) (Nat.not_lt.mpr hu)

/-- **A variable of the type of `choice` at `Sort u` with `k ≤ u + 1` is not typed** by a derivation with
`Bounded (k + 2)`. By `Der.lowPi_of_bounded` it also does not occur inside the terms of such a derivation. -/
theorem choice_top_var_not_typed {k u n : Nat} (hu : k ≤ u + 1) {Γ : Ctx n} {i : Fin n}
    (hi : Γ.get i = wkClosed (choiceTy u)) {y t : Tm n} (d : Der Γ (.var i) y t) : ¬ d.Bounded (k + 2) := fun hd => by
  have h : Γ.LowVar (k + 2) i := (d.lowPi_of_bounded hd).1
  unfold Ctx.LowVar at h
  rw [hi] at h
  exact absurd (lt_of_lowPi_choiceTy h) (Nat.not_lt.mpr hu)

end TypeTheory
