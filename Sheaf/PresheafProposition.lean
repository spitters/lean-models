/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Presheaf

/-!
# Propositions of the presheaf model

The elements of `Ty.omega` at a stage `p` are the sieves on `p`: the predicates on the stages below `p` that are closed under
going to a smaller stage. One sieve is a restriction of another when the two agree at every stage below, as a
bi-implication. So propositions that imply each other are equal in the model (`Tm.propext`), without the axiom `propext`.
`Ty.prf P` is the type of proofs of `P`: at `(p, γ)` it has an element when the sieve of `P` contains `p`.

* `Ty.quot`: the quotient of a type by a relation that is an equivalence at each stage and stable under restriction. It has
  the elements of the type, with the relation as equality. Quotients are sound (`Tm.quot_sound`) and effective
  (`Tm.quot_exact`), and `Tm.quotLift_app` is the computation rule of the eliminator.
* `Ty.const`: the constant type on a small setoid.
* `Ty.Iso`: isomorphisms of types.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid)

variable {K : BasePreorder.{u}}

/-! ## The type of propositions -/

/-- A sieve on `p`: a predicate on the stages below `p`, closed under going later. -/
abbrev Sieve (K : BasePreorder.{u}) (p : K.P) : Type u :=
  {S : ∀ q, K.le q p → Prop // ∀ q s (h : K.le q p) (h' : K.le s q), S q h → S s (K.trans h' h)}

/-- The Yoneda-style restriction of a sieve. -/
def Sieve.res {p q : K.P} (h : K.le q p) (S : Sieve K p) : Sieve K q :=
  ⟨fun s h' => S.1 s (K.trans h' h), fun _ _ h₁ h₂ x => S.2 _ _ (K.trans h₁ h) h₂ x⟩

section Omega

variable {Γ Δ : Ctx K}

/-- The type of propositions: sieves, related along `h` when they agree below the target. -/
def Ty.omega (Γ : Ctx K) : Ty Γ where
  V := fun p _ => Sieve K p
  R := fun {_ q h _ _} _ S T => ∀ s (h' : K.le s q), S.1 s (K.trans h' h) ↔ T.1 s h'
  R_refl := fun _ _ _ _ _ => Iff.rfl
  R_symm := fun e s h' => (e s h').symm
  R_trans := fun {_ _ _ _ h' _ _ _ _ _} {_ _ _} e e' t h'' => (e t (K.trans h'' h')).trans (e' t h'')
  res := fun {_ _ h _ _} _ S => Sieve.res h S
  res_R := fun _ _ _ _ => Iff.rfl
  R_func := fun e e' s h' => (e s h').symm.trans (e' s h')

theorem Ty.omega_sub (σ : Hom Δ Γ) : (Ty.omega Γ).sub σ = Ty.omega Δ := rfl

/-- The proofs of a proposition: inhabited at `(p, γ)` when its sieve contains `p`. -/
def Ty.prf (P : Tm Γ (Ty.omega Γ)) : Ty Γ where
  V := fun p γ => Proof.{u} ((P.V p γ).1 p (K.refl p))
  R := fun _ _ _ => True
  R_refl := fun _ _ _ => trivial
  R_symm := fun _ => trivial
  R_trans := fun _ _ => trivial
  res := fun {p q h _ _} r x =>
    ⟨⟨(P.R r q (K.refl q)).mp ((P.V p _).2 p q (K.refl p) h x.down.down)⟩⟩
  res_R := fun _ _ => trivial
  R_func := fun _ _ => trivial

/-- The membership of a later stage in the sieve of `P` at `p` is the truth of `P` there. -/
theorem Tm.sieve_iff (P : Tm Γ (Ty.omega Γ)) {p q : K.P} (h : K.le q p) (γ : Γ.V p) :
    (P.V p γ).1 q h ↔ (P.V q (Γ.res h γ)).1 q (K.refl q) :=
  P.R (Γ.res_R h γ) q (K.refl q)

/-- Propositional extensionality in the model: propositions that imply each other are equal.
The equality of `Ω` is stagewise bi-implication, so no axiom is used. -/
def Tm.propext {P Q : Tm Γ (Ty.omega Γ)}
    (f : Tm (ext Γ (Ty.prf P)) ((Ty.prf Q).sub (wk (Ty.prf P))))
    (g : Tm (ext Γ (Ty.prf Q)) ((Ty.prf P).sub (wk (Ty.prf Q)))) :
    Tm Γ (Ty.id P Q) where
  V := fun _ γ => ⟨⟨fun s h' =>
    ⟨fun x => (Q.sieve_iff h' γ).mpr
        (f.V s ⟨Γ.res h' γ, ⟨⟨(P.sieve_iff h' γ).mp x⟩⟩⟩).down.down,
      fun y => (P.sieve_iff h' γ).mpr
        (g.V s ⟨Γ.res h' γ, ⟨⟨(Q.sieve_iff h' γ).mp y⟩⟩⟩).down.down⟩⟩⟩
  R := fun _ => trivial

end Omega

/-! ## Constant types -/

section Const

variable {Γ Δ : Ctx K}

/-- The constant type on a small setoid: the same elements at every stage, the setoid equality
as restriction relation. -/
def Ty.const (Γ : Ctx K) (X : SmallSetoid.{u}) : Ty Γ where
  V := fun _ _ => X.carrier
  R := fun _ x y => X.eqv x y
  R_refl := fun _ _ x => X.eqv_refl x
  R_symm := fun h => X.eqv_symm h
  R_trans := fun h h' => X.eqv_trans h h'
  res := fun _ x => x
  res_R := fun _ x => X.eqv_refl x
  R_func := fun h h' => X.eqv_trans (X.eqv_symm h) h'

end Const

/-! ## Quotients -/

section Quotient

variable {Γ Δ : Ctx K}

/-- A quotienting relation: an equivalence at each stage and element of the context, stable
under restriction. -/
structure QuotRel (A : Ty Γ) : Type u where
  /-- The relation. -/
  Q : ∀ p γ, A.V p γ → A.V p γ → Prop
  /-- Reflexivity. -/
  Q_refl : ∀ p γ a, Q p γ a a
  /-- Symmetry. -/
  Q_symm : ∀ {p γ a b}, Q p γ a b → Q p γ b a
  /-- Transitivity. -/
  Q_trans : ∀ {p γ a b c}, Q p γ a b → Q p γ b c → Q p γ a c
  /-- Stability under restriction. -/
  Q_res : ∀ {p q} {h : K.le q p} {γ γ'} {r : Γ.R h γ γ'} {a b a' b'},
    A.R r a a' → A.R r b b' → Q p γ a b → Q q γ' a' b'

variable {A : Ty Γ}

/-- The quotient relation is coarser than the setoid equality. -/
theorem QuotRel.Q_of_R (Q : QuotRel A) {p : K.P} {γ : Γ.V p} {a b : A.V p γ}
    (h : A.R (Γ.R_refl p γ) a b) : Q.Q p γ a b :=
  Q.Q_res (A.R_refl p γ a) h (Q.Q_refl p γ a)

/-- The quotient: `a'` is a restriction of `a` when it is related to a restriction of `a`. -/
def Ty.quot (A : Ty Γ) (Q : QuotRel A) : Ty Γ where
  V := A.V
  R := fun {_ q _ _ γ'} r a a' => ∃ b, A.R r a b ∧ Q.Q q γ' b a'
  R_refl := fun p γ a => ⟨a, A.R_refl p γ a, Q.Q_refl p γ a⟩
  R_symm := fun {_ _ _ r _ a'} e => by
    obtain ⟨b, e₁, e₂⟩ := e
    exact ⟨A.res (Γ.R_symm r) a', A.res_R _ a',
      Q.Q_symm (Q.Q_res (A.R_symm e₁) (A.res_R _ a') e₂)⟩
  R_trans := fun {_ _ _ _ _ _ _ _ _ r₂} {_ _ _} e e' => by
    obtain ⟨b, e₁, e₂⟩ := e
    obtain ⟨c, e₁', e₂'⟩ := e'
    exact ⟨A.res r₂ b, A.R_trans e₁ (A.res_R r₂ b),
      Q.Q_trans (Q.Q_res (A.res_R r₂ b) e₁' e₂) e₂'⟩
  res := fun r a => A.res r a
  res_R := fun {_ q _ _ γ'} r a => ⟨A.res r a, A.res_R r a, Q.Q_refl q γ' _⟩
  R_func := fun {_ _ _ _ _ _ r₁ r₂} {_ b _} e e' => by
    obtain ⟨c₁, e₁, e₂⟩ := e
    obtain ⟨c₂, e₁', e₂'⟩ := e'
    exact ⟨A.res (Γ.R_func r₁ r₂) b, A.res_R _ b,
      Q.Q_trans (Q.Q_symm (Q.Q_res (A.R_func e₁ e₁') (A.res_R _ b) e₂)) e₂'⟩

/-- The class of a term. -/
def Tm.quotMk (Q : QuotRel A) (a : Tm Γ A) : Tm Γ (Ty.quot A Q) where
  V := a.V
  R := fun {_ q _ _ γ'} r => ⟨a.V q γ', a.R r, Q.Q_refl q γ' _⟩

/-- Soundness: related terms have identical classes. -/
def Tm.quot_sound (Q : QuotRel A) {a b : Tm Γ A} (h : ∀ p γ, Q.Q p γ (a.V p γ) (b.V p γ)) :
    Tm Γ (Ty.id (Tm.quotMk Q a) (Tm.quotMk Q b)) where
  V := fun p γ => ⟨⟨⟨a.V p γ, A.R_refl p γ _, h p γ⟩⟩⟩
  R := fun _ => trivial

/-- Effectiveness: terms with identical classes are related. -/
theorem Tm.quot_exact (Q : QuotRel A) {a b : Tm Γ A}
    (e : Tm Γ (Ty.id (Tm.quotMk Q a) (Tm.quotMk Q b))) (p : K.P) (γ : Γ.V p) :
    Q.Q p γ (a.V p γ) (b.V p γ) := by
  obtain ⟨c, e₁, e₂⟩ := (e.V p γ).down.down
  exact Q.Q_trans (Q.Q_of_R e₁) e₂

/-- The eliminator into a type `C` that does not depend on the quotient: a function on `A`
that sends `Q`-related elements to equal values. -/
def Tm.quotLift (Q : QuotRel A) {C : Ty Γ} (f : Tm Γ (Ty.pi A (C.sub (wk A))))
    (resp : ∀ p γ a b, Q.Q p γ a b →
      C.R (Γ.R_refl p γ) ((f.V p γ).1 p (K.refl p) γ (Γ.R_refl p γ) a)
        ((f.V p γ).1 p (K.refl p) γ (Γ.R_refl p γ) b)) :
    Tm Γ (Ty.pi (Ty.quot A Q) (C.sub (wk (Ty.quot A Q)))) where
  V := fun p γ => ⟨(f.V p γ).1, fun q s h h' γ' γ'' r r' a a' ra => by
    obtain ⟨b, e₁, e₂⟩ := ra
    exact C.R_trans ((f.V p γ).2 q s h h' γ' γ'' r r' a b e₁)
      (C.R_trans (f.R (Γ.R_trans r r') s (K.refl s) γ'' (Γ.R_refl s γ'') b)
        (C.R_trans (resp s γ'' _ _ e₂)
          (C.R_symm (f.R (Γ.R_trans r r') s (K.refl s) γ'' (Γ.R_refl s γ'') a'))))⟩
  R := fun r => f.R r

/-- The computation rule of the eliminator: on a class it is the function. -/
theorem Tm.quotLift_app (Q : QuotRel A) {C : Ty Γ} (f : Tm Γ (Ty.pi A (C.sub (wk A))))
    (resp : ∀ p γ a b, Q.Q p γ a b →
      C.R (Γ.R_refl p γ) ((f.V p γ).1 p (K.refl p) γ (Γ.R_refl p γ) a)
        ((f.V p γ).1 p (K.refl p) γ (Γ.R_refl p γ) b))
    (a : Tm Γ A) (p : K.P) (γ : Γ.V p) :
    (Tm.app (Tm.quotLift Q f resp)).V p ⟨γ, (Tm.quotMk Q a).V p γ⟩ =
      (Tm.app f).V p ⟨γ, a.V p γ⟩ := rfl

end Quotient

end Sheaf
