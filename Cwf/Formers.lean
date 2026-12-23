/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Basic

/-!
# The formers of Lean's type theory over a natural model

Each former is a structure over a natural model `M : CwF C`, in Awodey's style: a type former is
a natural operation on `Ty`, its introduction and elimination are natural operations on `Tm`,
and the `β` and `η` laws are equations of terms (hence of morphisms, through `pair`).

* `Univ`: the universe tower. `U ℓ : Ty (ℓ + 1) Γ` is natural in `Γ`; its terms are the codes of
  the types of level `ℓ` (`code`, `el`, a bijection natural in `Γ`): universes à la Tarski with
  the decoding an isomorphism (Awodey §3; Hofmann, *Syntax and semantics of dependent types*,
  §4.3, for universes in categories with families).
* `OmegaF`: `Ω`. The types of level `0` are the propositions. `Ω` is `U 0` (`Univ.omegaTy`): the
  impredicative universe of subsingletons. Proof irrelevance (`prop_irrel`: two terms of the same
  level-`0` type are equal); every subsingleton type (`IsSubsingleton`: any two terms of any of
  its substitution instances are equal) **without computational content** (`NoContent`: a predicate on
  types, stable under substitution, true at level `0`) is classified by a proposition
  (`classify`, with terms both ways, `classifyIn` and `classifyOut`); the classifying
  proposition is unique (`prop_ext`: propositions that entail each other are equal). This is the
  subobject classifier restricted to the display maps of subsingleton types in `NoContent`. (In a
  realizability model one can take for `NoContent` the families of `∇` assemblies, whose subsingletons are
  the regular subobjects that `∇2` classifies; van Oosten, *Realizability*, 2008, §1.5.) `NoContent` holds
  of the types of level `0` only in `SetCwF.omega`, `GpdCwF.omega` and `ContF.omega`, and of every
  type (`OmegaF.NoContentTotal`) in `SetCwF.omegaTotal` and `GpdCwF.omegaTotal`. In a product of models it
  holds of the pairs of types with `NoContent` in both components (`OmegaF.prod`).
* `PiF r`: `Π`-types landing in the level `r ℓ ℓ'`, for a rule `r : Nat → Nat → Nat`; `lam` and
  its inverse `unlam` on terms of a `Π`-type, with `β` (`unlam_lam`) and `η` (`lam_unlam`);
  application is derived (`PiF.app`). Lean's rule is `imax` (`Level.imax`): `Π` into `Ω` over a
  type of any level lands in `Ω`. The predicative rule is `max`. `PiRule r` (the value of `r` is `0`
  only at codomains of level `0`) is what the glued model asks of `r`.
-/

namespace Cwf

universe u v w

/-! ## Rules for the level of a `Π`-type -/

/-- **A level rule for `Π`-types** whose value is `0` only when the codomain has level `0`. Then
the families of a glued `Π` at level `0` are functions into subsingletons (`Cwf/GluePi.lean`). -/
class PiRule (r : Nat → Nat → Nat) : Prop where
  eq_zero : ∀ {ℓ ℓ' : Nat}, r ℓ ℓ' = 0 → ℓ' = 0

/-- **Lean's rule** `imax`: `0` at a codomain of level `0`, the maximum otherwise. -/
def Level.imax (ℓ ℓ' : Nat) : Nat := if ℓ' = 0 then 0 else Nat.max ℓ ℓ'

instance : PiRule Level.imax where
  eq_zero {ℓ ℓ'} h := by
    cases ℓ' with
    | zero => rfl
    | succ n => exact absurd (Nat.le_zero.mp (h ▸ Nat.le_max_right ℓ (n + 1))) (Nat.succ_ne_zero n)

instance : PiRule Nat.max where
  eq_zero {ℓ ℓ'} h := Nat.le_zero.mp (h ▸ Nat.le_max_right ℓ ℓ')

namespace CwF

variable {C : Cat.{u, v}} (M : CwF.{u, v, w} C)

/-! ## The universe tower -/

/-- **The universe tower**: a universe `U ℓ` of level `ℓ + 1`, natural in the context, whose
terms are exactly the codes of the types of level `ℓ`. -/
structure Univ where
  /-- The universe of level `ℓ`, a type of level `ℓ + 1`. -/
  U : (ℓ : Nat) → (Γ : C.Obj) → M.Ty (ℓ + 1) Γ
  subTy_U : ∀ (ℓ : Nat) {Δ Γ : C.Obj} (σ : C.Hom Δ Γ), M.subTy σ (U ℓ Γ) = U ℓ Δ
  /-- The code of a type. -/
  code : {ℓ : Nat} → {Γ : C.Obj} → M.Ty ℓ Γ → M.Tm (ℓ + 1) Γ
  tp_code : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ), M.tp (code A) = U ℓ Γ
  subTm_code : ∀ {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ),
    M.subTm σ (code A) = code (M.subTy σ A)
  /-- The decoding of a term of the universe. -/
  el : {ℓ : Nat} → {Γ : C.Obj} → (a : M.Tm (ℓ + 1) Γ) → M.tp a = U ℓ Γ → M.Ty ℓ Γ
  el_code : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (h : M.tp (code A) = U ℓ Γ), el (code A) h = A
  code_el : ∀ {ℓ : Nat} {Γ : C.Obj} (a : M.Tm (ℓ + 1) Γ) (h : M.tp a = U ℓ Γ), code (el a h) = a

namespace Univ

variable {M} (V : M.Univ)

/-- **`Ω`**: the universe of the propositions, a type of level `1`. -/
def omegaTy (Γ : C.Obj) : M.Ty 1 Γ := V.U 0 Γ

/-- The decoding is natural. -/
theorem el_subTm {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (a : M.Tm (ℓ + 1) Γ)
    (h : M.tp a = V.U ℓ Γ) (h' : M.tp (M.subTm σ a) = V.U ℓ Δ) :
    V.el (M.subTm σ a) h' = M.subTy σ (V.el a h) := by
  have e : M.subTm σ a = V.code (M.subTy σ (V.el a h)) := by
    rw [← V.subTm_code, V.code_el]
  have : ∀ (b : M.Tm (ℓ + 1) Δ) (hb : M.tp b = V.U ℓ Δ), b = V.code (M.subTy σ (V.el a h)) →
      V.el b hb = M.subTy σ (V.el a h) := by
    intro b hb hbe
    subst hbe
    exact V.el_code _ _
  exact this _ h' e

theorem code_injective {ℓ : Nat} {Γ : C.Obj} {A B : M.Ty ℓ Γ} (h : V.code A = V.code B) :
    A = B := by
  rw [← V.el_code A (V.tp_code A), ← V.el_code B (V.tp_code B)]
  have : ∀ (b : M.Tm (ℓ + 1) Γ) (hb : M.tp b = V.U ℓ Γ), b = V.code A →
      V.el (V.code A) (V.tp_code A) = V.el b hb := by
    intro b hb hbe
    subst hbe
    rfl
  exact this _ _ h.symm

end Univ

/-! ## `Ω`: propositions and the classifier of subsingletons -/

/-- A type is a **subsingleton** when any two terms of any of its substitution instances are
equal (equivalently, its display map is a monomorphism). -/
def IsSubsingleton {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) : Prop :=
  ∀ {Δ : C.Obj} (σ : C.Hom Δ Γ) (s t : M.Tm ℓ Δ), M.tp s = M.subTy σ A →
    M.tp t = M.subTy σ A → s = t

/-- **`Ω`, the impredicative universe of subsingletons**: the types of level `0` are
proof-irrelevant, every subsingleton type without computational content (`NoContent`) is classified by a
type of level `0`, and the classifying type is unique. -/
structure OmegaF where
  /-- Definitional proof irrelevance: two proofs of the same proposition are equal. -/
  prop_irrel : ∀ {Γ : C.Obj} (s t : M.Tm 0 Γ), M.tp s = M.tp t → s = t
  /-- The types without computational content (the subsingletons among them are classified). -/
  NoContent : {ℓ : Nat} → {Γ : C.Obj} → M.Ty ℓ Γ → Prop
  noContent_subTy : ∀ {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ), NoContent A → NoContent (M.subTy σ A)
  /-- The propositions have no computational content. -/
  noContent_prop : ∀ {Γ : C.Obj} (P : M.Ty 0 Γ), NoContent P
  /-- The proposition classifying a subsingleton type without computational content. -/
  classify : {ℓ : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → M.IsSubsingleton A → NoContent A → M.Ty 0 Γ
  /-- A term of the subsingleton gives a proof of its proposition. -/
  classifyIn : {ℓ : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → (h : M.IsSubsingleton A) →
    (hI : NoContent A) → M.Tm 0 (M.ext Γ A)
  tp_classifyIn : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (h : M.IsSubsingleton A) (hI : NoContent A),
    M.tp (classifyIn A h hI) = M.subTy (M.p A) (classify A h hI)
  /-- A proof of the proposition gives a term of the subsingleton. -/
  classifyOut : {ℓ : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → (h : M.IsSubsingleton A) →
    (hI : NoContent A) → M.Tm ℓ (M.ext Γ (classify A h hI))
  tp_classifyOut : ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (h : M.IsSubsingleton A) (hI : NoContent A),
    M.tp (classifyOut A h hI) = M.subTy (M.p (classify A h hI)) A
  /-- **Uniqueness of the classifying proposition** (`propext`): propositions that entail each
  other are equal. -/
  prop_ext : ∀ {Γ : C.Obj} (P Q : M.Ty 0 Γ) (f : M.Tm 0 (M.ext Γ P)) (g : M.Tm 0 (M.ext Γ Q)),
    M.tp f = M.subTy (M.p P) Q → M.tp g = M.subTy (M.p Q) P → P = Q

namespace OmegaF

variable {M} (O : M.OmegaF)

include O in
/-- Every type of level `0` is a subsingleton (proof irrelevance). -/
theorem isSubsingleton_prop {Γ : C.Obj} (P : M.Ty 0 Γ) : M.IsSubsingleton P :=
  fun _ s t hs ht => O.prop_irrel s t (hs.trans ht.symm)

/-- A proposition is classified by itself. -/
theorem classify_prop {Γ : C.Obj} (P : M.Ty 0 Γ) (h : M.IsSubsingleton P) (hI : O.NoContent P) :
    O.classify P h hI = P :=
  (O.prop_ext P (O.classify P h hI) (O.classifyIn P h hI) (O.classifyOut P h hI)
    (O.tp_classifyIn P h hI) (O.tp_classifyOut P h hI)).symm

/-- **`NoContent` is total**: every type is without computational content, so every subsingleton is
classified. -/
def NoContentTotal : Prop := ∀ {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ), O.NoContent A

/-- **`NoContent` is total**, as a class, for use as an instance argument. -/
class Total : Prop where
  total : O.NoContentTotal

/-- Under `Total`, every type is without computational content. -/
theorem noContent_of_total [O.Total] {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) : O.NoContent A := Total.total A

end OmegaF

/-! ## `Π`-types -/

/-- **`Π`-types** (Awodey §2.3): the type former `Pi`, natural in the context through the
weakening `wk`, and the bijection `lam`/`unlam` between terms of `Pi A B` and terms of `B` over
`ext Γ A`, natural in the context (`subTm_lam`), with `β` and `η`. The level is `r ℓ ℓ'`; at
`r = imax`, `Pi` into a type of level `0` is a type of level `0` (impredicativity). -/
structure PiF (r : Nat → Nat → Nat) where
  /-- The dependent product. -/
  Pi : {ℓ ℓ' : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → M.Ty ℓ' (M.ext Γ A) →
    M.Ty (r ℓ ℓ') Γ
  subTy_Pi : ∀ {ℓ ℓ' : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ)
    (B : M.Ty ℓ' (M.ext Γ A)), M.subTy σ (Pi A B) = Pi (M.subTy σ A) (M.subTy (M.wk σ A) B)
  /-- `λ`-abstraction. -/
  lam : {ℓ ℓ' : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → M.Tm ℓ' (M.ext Γ A) →
    M.Tm (r ℓ ℓ') Γ
  tp_lam : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (b : M.Tm ℓ' (M.ext Γ A)),
    M.tp (lam A b) = Pi A (M.tp b)
  subTm_lam : ∀ {ℓ ℓ' : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ)
    (b : M.Tm ℓ' (M.ext Γ A)), M.subTm σ (lam A b) = lam (M.subTy σ A) (M.subTm (M.wk σ A) b)
  /-- The inverse of `λ`: the body of a term of a `Π`-type. -/
  unlam : {ℓ ℓ' : Nat} → {Γ : C.Obj} → (A : M.Ty ℓ Γ) → (B : M.Ty ℓ' (M.ext Γ A)) →
    (f : M.Tm (r ℓ ℓ') Γ) → M.tp f = Pi A B → M.Tm ℓ' (M.ext Γ A)
  tp_unlam : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (B : M.Ty ℓ' (M.ext Γ A))
    (f : M.Tm (r ℓ ℓ') Γ) (h : M.tp f = Pi A B), M.tp (unlam A B f h) = B
  /-- `β`. -/
  unlam_lam : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (b : M.Tm ℓ' (M.ext Γ A))
    (h : M.tp (lam A b) = Pi A (M.tp b)), unlam A (M.tp b) (lam A b) h = b
  /-- `η`. -/
  lam_unlam : ∀ {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (B : M.Ty ℓ' (M.ext Γ A))
    (f : M.Tm (r ℓ ℓ') Γ) (h : M.tp f = Pi A B), lam A (unlam A B f h) = f

namespace PiF

variable {M}

/-- **Impredicativity**: `Π` over a type of any level into a proposition is a proposition. -/
def piProp (P : M.PiF Level.imax) {ℓ : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (B : M.Ty 0 (M.ext Γ A)) :
    M.Ty 0 Γ :=
  P.Pi A B

variable {r : Nat → Nat → Nat} (P : M.PiF r)

/-- **Application**, derived: the body substituted by the argument. -/
def app {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (B : M.Ty ℓ' (M.ext Γ A))
    (f : M.Tm (r ℓ ℓ') Γ) (hf : M.tp f = P.Pi A B) (a : M.Tm ℓ Γ) (ha : M.tp a = A) :
    M.Tm ℓ' Γ :=
  M.subTm (M.sec a ha) (P.unlam A B f hf)

theorem tp_app {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (B : M.Ty ℓ' (M.ext Γ A))
    (f : M.Tm (r ℓ ℓ') Γ) (hf : M.tp f = P.Pi A B) (a : M.Tm ℓ Γ) (ha : M.tp a = A) :
    M.tp (P.app A B f hf a ha) = M.subTy (M.sec a ha) B := by
  rw [app, M.tp_subTm, P.tp_unlam]

/-- `unlam` does not depend on the proof of the typing equation and respects equal
arguments. -/
theorem unlam_congr {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) {B B' : M.Ty ℓ' (M.ext Γ A)}
    {f f' : M.Tm (r ℓ ℓ') Γ} (hB : B = B') (hf : f = f') (h : M.tp f = P.Pi A B)
    (h' : M.tp f' = P.Pi A B') : P.unlam A B f h = P.unlam A B' f' h' := by
  subst hB hf
  rfl

/-- **`β` for application**: `(λ b) a = b[a]`. -/
theorem app_lam {ℓ ℓ' : Nat} {Γ : C.Obj} (A : M.Ty ℓ Γ) (b : M.Tm ℓ' (M.ext Γ A))
    (h : M.tp (P.lam A b) = P.Pi A (M.tp b)) (a : M.Tm ℓ Γ) (ha : M.tp a = A) :
    P.app A (M.tp b) (P.lam A b) h a ha = M.subTm (M.sec a ha) b := by
  rw [app, P.unlam_lam]

/-- `unlam` is natural in the context. -/
theorem subTm_unlam {ℓ ℓ' : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ)
    (B : M.Ty ℓ' (M.ext Γ A)) (f : M.Tm (r ℓ ℓ') Γ) (h : M.tp f = P.Pi A B)
    (h' : M.tp (M.subTm σ f) = P.Pi (M.subTy σ A) (M.subTy (M.wk σ A) B)) :
    M.subTm (M.wk σ A) (P.unlam A B f h) =
      P.unlam (M.subTy σ A) (M.subTy (M.wk σ A) B) (M.subTm σ f) h' := by
  have e : M.subTm σ f = P.lam (M.subTy σ A) (M.subTm (M.wk σ A) (P.unlam A B f h)) := by
    rw [← P.subTm_lam, P.lam_unlam]
  have hb : M.tp (M.subTm (M.wk σ A) (P.unlam A B f h)) = M.subTy (M.wk σ A) B := by
    rw [M.tp_subTm, P.tp_unlam]
  rw [P.unlam_congr (M.subTy σ A) hb.symm e h' (by rw [← e]; exact h'.trans (by rw [hb])),
    P.unlam_lam]

end PiF

end CwF

end Cwf
