/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.PresheafProposition

/-!
# Natural numbers of the presheaf model

The natural numbers are the constant presheaf on `ℕ`. The eliminator `Tm.natRec` into a type over the context extended by
`Ty.nat` is defined at each stage by recursion on the numeral; it is natural by induction (`natRecV_R`). The
computation rules hold by `rfl` (`Tm.natRec_zero`, `Tm.natRec_succ`).
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid)

variable {K : BasePreorder.{u}} {Γ Δ : Ctx K}

/-- The natural numbers: the constant presheaf on `ℕ`. -/
abbrev Ty.nat (Γ : Ctx K) : Ty Γ := Ty.const Γ (SmallSetoid.ofEq (ULift.{u} Nat))

/-- Zero. -/
def Tm.zero : Tm Γ (Ty.nat Γ) where
  V := fun _ _ => ⟨0⟩
  R := fun _ => rfl

/-- Successor. -/
def Tm.succ (n : Tm Γ (Ty.nat Γ)) : Tm Γ (Ty.nat Γ) where
  V := fun p γ => ⟨(n.V p γ).down + 1⟩
  R := fun r => congrArg (fun m : ULift.{u} Nat => (⟨m.down + 1⟩ : ULift.{u} Nat)) (n.R r)

/-- The substitution that sends the last two variables `n, c` to `n + 1`. -/
def succSub (C : Ty (ext Γ (Ty.nat Γ))) : Hom (ext (ext Γ (Ty.nat Γ)) C) (ext Γ (Ty.nat Γ)) :=
  extend ((wk (Ty.nat Γ)).comp (wk C)) (Tm.succ ((var (Ty.nat Γ)).sub (wk C)))

variable (C : Ty (ext Γ (Ty.nat Γ))) (z : Tm Γ (C.sub (inst Tm.zero)))
  (s : Tm (ext (ext Γ (Ty.nat Γ)) C) (C.sub (succSub C)))

/-- The eliminator at a stage and an element of the context, by recursion on the numeral. -/
def natRecV (p : K.P) (γ : Γ.V p) : ∀ n : Nat, C.V p ⟨γ, ⟨n⟩⟩
  | 0 => z.V p γ
  | k + 1 => s.V p ⟨⟨γ, ⟨k⟩⟩, natRecV p γ k⟩

/-- Naturality of the eliminator, by induction. -/
theorem natRecV_R {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ') :
    ∀ n : Nat, C.R (edge (A := Ty.nat Γ) (a := ⟨n⟩) (a' := ⟨n⟩) r rfl)
      (natRecV C z s p γ n) (natRecV C z s q γ' n)
  | 0 => z.R r
  | k + 1 => s.R (edge (edge (A := Ty.nat Γ) (a := ⟨k⟩) (a' := ⟨k⟩) r rfl)
      (natRecV_R r k))

/-- The dependent eliminator of the natural numbers. -/
def Tm.natRec : Tm (ext Γ (Ty.nat Γ)) C where
  V := fun p x => natRecV C z s p x.1 x.2.down
  R := fun {_ _ _ x y} e => by
    obtain ⟨γ, ⟨n⟩⟩ := x
    obtain ⟨γ', ⟨m⟩⟩ := y
    obtain ⟨r, hn⟩ := e
    cases hn
    exact natRecV_R C z s r n

/-- The computation rule at zero. -/
theorem Tm.natRec_zero : (Tm.natRec C z s).sub (inst Tm.zero) = z := rfl

/-- The computation rule at a successor. -/
theorem Tm.natRec_succ (n : Tm Γ (Ty.nat Γ)) :
    (Tm.natRec C z s).sub (inst (Tm.succ n)) =
      s.sub (extend (inst n) ((Tm.natRec C z s).sub (inst n))) := rfl

end Sheaf
