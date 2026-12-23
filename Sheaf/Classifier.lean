/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Basic

/-!
# The classifier of closed predicates

A predicate on the elements of a type `A` is closed (`ClosedPred`) when it is stable under restriction and holds of an
element as soon as it holds of all restrictions to a dense sieve.

* `ClosedPred.char`, `ClosedPred.ofChar`: closed predicates on `A` are the terms of `Ty.omegaClosed` in the context extended
  by `A`; the two maps are inverse (`ClosedPred.ofChar_char`, `ClosedPred.char_ofChar`). So the closed sieves are the subobject
  classifier of the sheaves.
* `Ty.IsSheaf.subtype`: the subtype of a sheaf given by a closed predicate is a sheaf.
* `SheafType`: the types that are sheaves, closed under substitution (`SheafType.sub`), `Σ`, `Π`, identity types, the closed
  sieves and their proofs.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid)

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx K}

omit [Topology K] in
/-- Division of relations: if `a'` restricts `a` along `h` and `a''` restricts `a` along
`h' ∘ h`, then `a''` restricts `a'` along `h'`. -/
theorem Ty.R_div (A : Ty Γ) {p q s : K.P} {h : K.le q p} {h' : K.le s q} {γ : Γ.V p}
    {γ' : Γ.V q} {γ'' : Γ.V s} {r : Γ.R h γ γ'} (e : Γ.R h' γ' γ'')
    {r'' : Γ.R (K.trans h' h) γ γ''} {a : A.V p γ} {a' : A.V q γ'} {a'' : A.V s γ''}
    (ha : A.R r a a') (ha'' : A.R r'' a a'') : A.R e a' a'' :=
  A.R_trans (A.res_R e a') (A.R_func (A.R_trans ha (A.res_R e a')) ha'')

/-! ## Proofs of closed propositions -/

/-- The proofs of a closed proposition form a sheaf. -/
def Ty.IsSheaf.prf (P : Tm Γ (Ty.omegaClosed Γ)) : (Ty.prf (Tm.ofClosed P)).IsSheaf where
  separated := fun _ _ _ _ _ _ _ => trivial
  glue := fun p γ C x _ => ⟨⟨(P.V p γ).2 p (K.refl p)
    (Topology.mono C.sieve _ (fun t k m => m.elim fun m =>
      ((Tm.ofClosed P).sieve_iff k γ).mpr (x t k m (Γ.res k γ) (Γ.res_R k γ)).down.down)
      p (K.refl p) C.sieve_dense)⟩⟩
  glue_amalg := fun _ _ _ _ _ _ _ _ _ _ => trivial

/-! ## Closed predicates -/

/-- A closed predicate on `A`: stable under restriction, and true of an element when true of all
its restrictions to a dense sieve. -/
structure ClosedPred (A : Ty Γ) : Type u where
  /-- The predicate. -/
  φ : ∀ p γ, A.V p γ → Prop
  /-- Stability under restriction. -/
  φ_R : ∀ {p q} {h : K.le q p} {γ γ'} {r : Γ.R h γ γ'} {a a'}, A.R r a a' → φ p γ a → φ q γ' a'
  /-- Closedness. -/
  φ_closed : ∀ p γ a (S : Sieve K p), S.Dense →
    (∀ q (h : K.le q p), S.1 q h → ∀ γ' (r : Γ.R h γ γ') a', A.R r a a' → φ q γ' a') → φ p γ a

variable {A : Ty Γ}

/-- The sieve of the stages at which every restriction of `a` satisfies the predicate. -/
def ClosedPred.sieve (P : ClosedPred A) {p : K.P} (γ : Γ.V p) (a : A.V p γ) : Sieve K p :=
  ⟨fun q h => ∀ γ' (r : Γ.R h γ γ') a', A.R r a a' → P.φ q γ' a',
    fun _ _ h h' H _ r'' _ ha'' =>
      P.φ_R (A.R_div (Ctx.res_edge Γ h h' _ (Γ.res_R h γ) r'') (A.res_R (Γ.res_R h γ) a) ha'')
        (H _ (Γ.res_R h γ) _ (A.res_R _ a))⟩

theorem ClosedPred.sieve_closed (P : ClosedPred A) {p : K.P} (γ : Γ.V p) (a : A.V p γ) (q : K.P)
    (h : K.le q p) (J : (Topology.j (P.sieve γ a)).1 q h) : (P.sieve γ a).1 q h :=
  fun γ' r a' ha' => P.φ_closed q γ' a' (Sieve.res h (P.sieve γ a))
    ((Topology.j_iff_dense h _).mp J)
    fun _ _ m γt rt b hb => m γt (Γ.R_trans r rt) b (A.R_trans ha' hb)

/-- The characteristic map of a closed predicate. -/
def ClosedPred.char (P : ClosedPred A) : Tm (ext Γ A) (Ty.omegaClosed (ext Γ A)) where
  V := fun _ x => ⟨P.sieve x.1 x.2, P.sieve_closed x.1 x.2⟩
  R := fun {_ _ h _ _} e _ h' =>
    ⟨fun H _ rs _ has => H _ (Γ.R_trans e.fst rs) _ (A.R_trans e.snd has),
      fun H _ rs _ has =>
        H _ (Ctx.res_edge Γ h h' _ e.fst rs) _ (A.R_div _ e.snd has)⟩

/-- The predicate of a term of `Ty.omegaClosed`: the closed sieve contains the stage. -/
def ClosedPred.ofChar (χ : Tm (ext Γ A) (Ty.omegaClosed (ext Γ A))) : ClosedPred A where
  φ := fun p γ a => (χ.V p ⟨γ, a⟩).1.1 p (K.refl p)
  φ_R := fun {p q h _ _ r} {_ _} ha x =>
    (χ.R (edge r ha) q (K.refl q)).mp ((χ.V p _).1.2 p q (K.refl p) h x)
  φ_closed := fun p γ a S hS H => (χ.V p ⟨γ, a⟩).2 p (K.refl p)
    (Topology.mono S _ (fun t k m => (χ.R ((ext Γ A).res_R k ⟨γ, a⟩) t (K.refl t)).mpr
      (H t k m _ (Γ.res_R _ γ) _ (A.res_R _ a))) p (K.refl p) hS)

/-- The predicate of the characteristic map is the predicate. -/
theorem ClosedPred.ofChar_char (P : ClosedPred A) {p : K.P} (γ : Γ.V p) (a : A.V p γ) :
    (ClosedPred.ofChar P.char).φ p γ a ↔ P.φ p γ a :=
  ⟨fun H => H γ (Γ.R_refl p γ) a (A.R_refl p γ a), fun x _ _ _ ha => P.φ_R ha x⟩

/-- The characteristic map of the predicate of a term of `Ty.omegaClosed` is that term, as an identity of
the model. -/
def ClosedPred.char_ofChar (χ : Tm (ext Γ A) (Ty.omegaClosed (ext Γ A))) :
    Tm (ext Γ A) (Ty.id (ClosedPred.ofChar χ).char χ) where
  V := fun _ x => ⟨⟨fun s h' =>
    ⟨fun H => (χ.R ((ext Γ A).res_R h' x) s (K.refl s)).mpr
        (H _ (Γ.res_R h' x.1) _ (A.res_R _ x.2)),
      fun y _ rs _ has => (χ.R (edge rs has) s (K.refl s)).mp y⟩⟩⟩
  R := fun _ => trivial

/-- The subtype of a sheaf cut out by a closed predicate is a sheaf. -/
def Ty.IsSheaf.subtype (hA : A.IsSheaf) (P : ClosedPred A) :
    (Ty.sigma A (Ty.prf (Tm.ofClosed P.char))).IsSheaf :=
  Ty.IsSheaf.sigma hA (Ty.IsSheaf.prf P.char)

/-! ## The sub-category-with-families of sheaves -/

/-- A sheaf type over `Γ`. -/
structure SheafType (Γ : Ctx K) : Type (u + 1) where
  /-- The type. -/
  ty : Ty Γ
  /-- It is a sheaf. -/
  sh : ty.IsSheaf

variable {Δ Θ : Ctx K}

/-- Substitution of sheaf types. -/
def SheafType.sub (X : SheafType Γ) (σ : Hom Δ Γ) : SheafType Δ := ⟨X.ty.sub σ, X.sh.sub σ⟩

/-- Σ of sheaf types. -/
def SheafType.sigma (X : SheafType Γ) (Y : SheafType (ext Γ X.ty)) : SheafType Γ :=
  ⟨Ty.sigma X.ty Y.ty, Ty.IsSheaf.sigma X.sh Y.sh⟩

/-- Π into a sheaf type (any domain). -/
def SheafType.pi (A : Ty Γ) (Y : SheafType (ext Γ A)) : SheafType Γ := ⟨Ty.pi A Y.ty, Ty.IsSheaf.pi Y.sh⟩

/-- The identity type of a sheaf type. -/
def SheafType.id (X : SheafType Γ) (a b : Tm Γ X.ty) : SheafType Γ := ⟨Ty.id a b, Ty.IsSheaf.id X.sh.separated a b⟩

/-- The sheaf of closed propositions. -/
def SheafType.omegaClosed (Γ : Ctx K) : SheafType Γ := ⟨Ty.omegaClosed Γ, Ty.IsSheaf.omegaClosed⟩

/-- The sheaf of proofs of a closed proposition. -/
def SheafType.prf (P : Tm Γ (Ty.omegaClosed Γ)) : SheafType Γ := ⟨Ty.prf (Tm.ofClosed P), Ty.IsSheaf.prf P⟩

end Sheaf
