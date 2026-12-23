/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PropositionPi

/-!
# The context extension as a pullback

`ContextExtension.canonical`: for every map `tp : Tm → Ty` and every `A : Γ → Ty`, the pairs of a point of `Γ` and a term of
its type form a pullback. Pullbacks of presheaves are computed at every stage.
-/

set_option autoImplicit false

namespace SheafModel

universe v w c

open Sheaf

variable {K : BasePreorder.{v}}

/-- **The canonical chosen pullback of `tp` along `A`**: pairs of a point of `Γ` and an element of
`Tm` over its type, related componentwise. -/
def ContextExtension.canonical {Ty Tm : SetoidPresheaf.{v, w} K} (tp : SetoidPresheaf.Hom Tm Ty) {Γ : SetoidPresheaf.{v, max c w} K}
    (A : SetoidPresheaf.Hom Γ Ty) : ContextExtension tp A where
  obj :=
    { V := fun p => {x : Γ.V p × Tm.V p // Ty.R (K.refl p) (tp.map p x.2) (A.map p x.1)}
      R := fun h x y => Γ.R h x.1.1 y.1.1 ∧ Tm.R h x.1.2 y.1.2
      R_refl := fun p x => ⟨Γ.R_refl p x.1.1, Tm.R_refl p x.1.2⟩
      R_symm := fun e => ⟨Γ.R_symm e.1, Tm.R_symm e.2⟩
      R_trans := fun e e' => ⟨Γ.R_trans e.1 e'.1, Tm.R_trans e.2 e'.2⟩
      res := fun h x => ⟨(Γ.res h x.1.1, Tm.res h x.1.2),
        SetoidPresheaf.R_func' Ty x.2 (tp.rel (Tm.res_R h x.1.2)) (A.rel (Γ.res_R h x.1.1))⟩
      res_R := fun h x => ⟨Γ.res_R h x.1.1, Tm.res_R h x.1.2⟩
      R_func := fun e e' => ⟨Γ.R_func e.1 e'.1, Tm.R_func e.2 e'.2⟩ }
  disp :=
    { map := fun _ x => x.1.1
      rel := fun e => e.1 }
  var :=
    { map := fun _ x => x.1.2
      rel := fun e => e.2 }
  comm _ x := x.2
  lift σ a h :=
    { map := fun p d => ⟨(σ.map p d, a.map p d), h p d⟩
      rel := fun e => ⟨σ.rel e, a.rel e⟩ }
  lift_disp σ _ _ p d := Γ.R_refl p (σ.map p d)
  lift_var _ a _ p d := Tm.R_refl p (a.map p d)
  uniq _ _ hd hv p d := ⟨hd p d, hv p d⟩

variable [Topology K]

/-- Two proofs of propositions at a stage are related. -/
theorem omegaTm_irrel {p : K.P} (a b : (omegaTm K).V p) : (omegaTm K).R (K.refl p) a b :=
  fun _ h' => ⟨fun _ => b.1.1.2 _ _ (K.refl _) h' b.2, fun _ => a.1.1.2 _ _ (K.refl _) h' a.2⟩

end SheafModel
