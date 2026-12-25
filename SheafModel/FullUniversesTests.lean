/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.TowerInstances
import SheafModel.GlueTowerInstances

/-!
# Soundness for the whole theory in the models of the package

The theorems of `SheafModel/FullUniverses.lean` at the models with one, two, three and four universes: the presheaf
models over a preorder (the setoid models are the case of one stage), the sheaf models for a topology, and the sheaf
models for the double-negation topology. The only condition on a derivation is the number of its universes.
-/

set_option autoImplicit false

universe u v

namespace SheafModel

namespace Full

open Sheaf Sheaf.Glue TypeTheory

section Presheaf

variable (K : BasePreorder.{u}) {m : Nat} {Γ : Ctx m} {e₁ e₂ t : Tm m} (d : Der Γ e₁ e₂ t)

/-! ### Every derivation is interpreted in the presheaf models with enough universes -/

noncomputable example (h : d.universes ≤ 1) : Interp (presheafFull K).toFullModelCore Γ e₁ e₂ t := interpOf _ d h

noncomputable example (h : d.universes ≤ 2) : Interp (presheafFull2 K).toFullModelCore Γ e₁ e₂ t := interpOf _ d h

noncomputable example (h : d.universes ≤ 3) : Interp (presheafFull3 K).toFullModelCore Γ e₁ e₂ t := interpOf _ d h

noncomputable example (h : d.universes ≤ 4) : Interp (presheafFull4 K).toFullModelCore Γ e₁ e₂ t := interpOf _ d h

end Presheaf

section Sheaf

variable (K : BasePreorder.{v}) [Topology K] (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal)

/-! ### The sheaf models: consistency and numerals up to `Goal` -/

variable {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero))) (p : K.P)

include hG p

example (h : d.universes ≤ 2) : Goal := consistency_of_le (sheafModel2.{v, u} K Goal hG) p d h

example (h : d.universes ≤ 3) : Goal := consistency_of_le (sheafModel3.{v, u} K Goal hG) p d h

example (h : d.universes ≤ 4) : Goal := consistency_of_le (sheafModel4.{v, u} K Goal hG) p d h

variable {k k' : Nat} (c : Der Ctx.nil (numeral k) (numeral k') .nat) (hk : k = k' → Goal)

include hk

example (h : c.universes ≤ 2) : Goal := numerals_of_le (sheafModel2.{v, u} K Goal hG) p c h hk

example (h : c.universes ≤ 3) : Goal := numerals_of_le (sheafModel3.{v, u} K Goal hG) p c h hk

example (h : c.universes ≤ 4) : Goal := numerals_of_le (sheafModel4.{v, u} K Goal hG) p c h hk

end Sheaf

section NN

variable (K : BasePreorder.{v}) (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))

include p

/-! ### The double-negation topology: a closed derivation of `0 = 1` needs at least five universes -/

example : 2 < d.universes := lt_universes_of_false (nnModel2.{v, u} K) p d

example : 3 < d.universes := lt_universes_of_false (nnModel3.{v, u} K) p d

example : 4 < d.universes := lt_universes_of_false (nnModel4.{v, u} K) p d

end NN

end Full

end SheafModel
