/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.PresheafUniverseWPresheaf
import Sheaf.PresheafUniverseWTree

/-!
# The universe of presheaves has a code for the indexed W-type

Over a small preorder `K = BasePreorder.lift K₀`, for codes `i` of the indices, `a` of the shapes, `b` of the positions and
the index `src` of the child at a position:

* `ElCode.codeWIso`: the decoding of the code `Tm.codeW i a b src` is isomorphic to the indexed W-type of the model
  `Ty.W (ElCode i) (ElCode a) (ElCode b) src`, as types over the context of indices.

The maps are the translations `toWV` and `ofWV` between the trees of the code and the trees of the model. The elements of
the decoding are the natural trees of the code (`codeW_dom_iff`) and its relation along an edge is the relation of
restriction of trees (`codeW_R_iff`); the translations carry these to `WNat` and `WR`.

Not stated here: stability of `Tm.codeW` under substitution, and a constructor or recursor on the code; the recursor is
that of `Ty.W`, through the isomorphism.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid CodedSetoid CodedSetoid.carrier CodedSetoid.code)
open Sheaf.Code

variable {K₀ : BasePreorder.{u}} {Γ : Ctx (BasePreorder.lift K₀)}

section Iso

variable (i : Tm Γ (Ty.U Γ)) (a : Tm (ext Γ (ElCode i)) (Ty.U (ext Γ (ElCode i))))
  (b : Tm (ext (ext Γ (ElCode i)) (ElCode a)) (Ty.U (ext (ext Γ (ElCode i)) (ElCode a))))
  (src : Tm (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b))
    ((ElCode i).sub ((wk (ElCode i)).comp ((wk (ElCode a)).comp (wk (ElCode b))))))

/-- The edge from the point of the root of the code at `δ` to `δ`. -/
theorem rootEdge {p : (BasePreorder.lift K₀).P} (δ : (ext Γ (ElCode i)).V p) :
    (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl p)
      (idxPt i (wRoot i ((ext Γ (ElCode i)).res ((BasePreorder.lift K₀).refl p) δ))) δ :=
  (ext Γ (ElCode i)).R_symm ((ext Γ (ElCode i)).R_trans
    ((ext Γ (ElCode i)).res_R ((BasePreorder.lift K₀).refl p) δ)
    (⟨Γ.res_R (upLe (topStage p)) _, (ElCode i).res_R (Γ.res_R (upLe (topStage p)) _) _⟩ :
      (ext Γ (ElCode i)).R ((BasePreorder.lift K₀).refl p)
        ((ext Γ (ElCode i)).res ((BasePreorder.lift K₀).refl p) δ)
        ⟨Γ.at ((ext Γ (ElCode i)).res ((BasePreorder.lift K₀).refl p) δ).1 (topStage p),
          wRootEl i ((ext Γ (ElCode i)).res ((BasePreorder.lift K₀).refl p) δ)⟩))

/-- **The decoding of the code of the W-type is the indexed W-type of the model.** -/
noncomputable def ElCode.codeWIso :
    Ty.Iso (ElCode (Tm.codeW i a b src)) (Ty.W (ElCode i) (ElCode a) (ElCode b) src) where
  to := fun _ δ X => ⟨toWV i a b src X.down.1 δ (rootEdge i δ),
    toWV_nat i a b src X.down.1 δ (rootEdge i δ) ((codeW_dom_iff i a b src X.down.1).mp X.down.2)⟩
  inv := fun p δ w => ⟨⟨ofWV i a b src w.1 ((ext Γ (ElCode i)).res ((BasePreorder.lift K₀).refl p) δ).1
      ((BasePreorder.lift K₀).refl p) (wRootEl i _) ((ext Γ (ElCode i)).R_symm (rootEdge i δ)),
    (codeW_dom_iff i a b src _).mpr (ofWV_elt i a b src w.1 _ _ _ _ w.2)⟩⟩
  to_R := fun {_ _ h δ δ'} r {X Y} H =>
    toWV_R i a b src X.down.1 Y.down.1 δ (rootEdge i δ) δ' (rootEdge i δ') h ((codeW_R_iff i a b src r X Y).mp H)
  inv_R := fun {_ _ h _ _} r {w w'} H =>
    (codeW_R_iff i a b src r _ _).mpr (ofWV_R i a b src w.1 w'.1 _ _ _ _ _ _ _ _ h w.2 w'.2 H)
  inv_to := fun p δ X =>
    (codeW_R_iff i a b src ((ext Γ (ElCode i)).R_refl p δ) _ X).mpr
      (ofWV_toWV i a b src X.down.1 δ (rootEdge i δ) _ ((BasePreorder.lift K₀).refl p) (wRootEl i _)
        ((ext Γ (ElCode i)).R_symm (rootEdge i δ)) ((codeW_dom_iff i a b src X.down.1).mp X.down.2))
  to_inv := fun p δ w =>
    toWV_ofWV_at i a b src w.1 _ ((BasePreorder.lift K₀).refl p) (wRootEl i _)
      ((ext Γ (ElCode i)).R_symm (rootEdge i δ)) δ (rootEdge i δ) w.2

end Iso

end Sheaf
