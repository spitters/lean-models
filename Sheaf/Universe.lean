/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.SheafificationFamily
import Sheaf.UniverseDescent

/-!
# The universe of sheaves is a sheaf

The universe of sheaves is `Ty.sheafUniverse Γ`, the sheafification of the universe of codes with descent data. Its elements
at a stage are compatible families of codes over a cover, applied twice, and two of them are equal when they agree on a dense
sieve. It is a sheaf, for every topology (`Ty.IsSheaf.sheafUniverse`).

* `glueCode`: the amalgamation of a compatible family of codes. It restricts to each code of the family (`glueCode_amalg`)
  and is unique up to the equality of the universe (`glueCode_unique`).
* `ElSheaf T`: the decoding, by the sheafification of the family of all decodings; it is a sheaf (`Ty.IsSheaf.elSheaf`). On a
  code with descent data it is isomorphic to the decoding of that code (`ElSheaf.toSheafUniverseIso`).
* `ElSheaf.sigmaIso`, `ElSheaf.idIso`, `ElSheaf.piIso`: the universe has codes for `Σ`, identity types and, over a small
  preorder, `Π`.
* `ElGlue`: the same construction for any universe with a decoding.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid)

/-! ## Glued codes over any universe with a decoding -/

section Generic

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx K} {U : Ty Γ} (E : Ty (ext Γ U))

/-- The decoding of a glued code of a universe `U` with decoding `E`: the sheafified decoding at
the code. -/
def ElGlue (T : Tm Γ (Ty.sheafify U)) : Ty Γ := (Ty.sheafDep E).sub (inst T)

/-- The decoding of every glued code is a sheaf, for every decoding. -/
def Ty.IsSheaf.elGlue (T : Tm Γ (Ty.sheafify U)) : (ElGlue E T).IsSheaf :=
  (Ty.IsSheaf.sheafDep E).sub (inst T)

/-- For a decoding into sheaves, the decoding of a code as a glued code (the unit) is its
decoding. -/
def ElGlue.etaIso (hE : E.IsSheaf) (a : Tm Γ U) :
    Ty.Iso (ElGlue E (Tm.sheafEta a)) (E.sub (inst a)) :=
  (Ty.plusDepEtaIso (Ty.IsSheaf.plusDep E hE.separated) (Tm.plusEta a)).trans (Ty.plusDepEtaIso hE a)

end Generic

variable {K : BasePreorder.{u + 1}} [Topology K] {Γ : Ctx K}

/-! ## The universe -/

/-- The universe of sheaves: glued codes with descent data. -/
noncomputable abbrev Ty.sheafUniverse (Γ : Ctx K) : Ty Γ := Ty.sheafify (Ty.descentUniverse Γ)

/-- The universe of sheaves is a sheaf. -/
noncomputable def Ty.IsSheaf.sheafUniverse : (Ty.sheafUniverse Γ).IsSheaf := Ty.IsSheaf.sheafify _

/-- A code with descent data as a glued code (the unit). -/
noncomputable def Tm.toSheafUniverse (T : Tm Γ (Ty.descentUniverse Γ)) : Tm Γ (Ty.sheafUniverse Γ) := Tm.sheafEta T

/-! ## The gluing code former -/

section Glue

variable {p : K.P} {γ : Γ.V p} (C : Cover K p) (Φ : Fam (Ty.sheafUniverse Γ) γ C) (c : Fam.Compat Φ)

/-- The glued code of a compatible family of codes over a dense cover. -/
noncomputable def glueCode : (Ty.sheafUniverse Γ).V p γ := Ty.IsSheaf.sheafUniverse.glue p γ C Φ c

/-- The glued code is equal to each code it glues, on the stages of the cover. -/
theorem glueCode_amalg : Fam.Amalg Φ (glueCode C Φ c) :=
  Ty.IsSheaf.sheafUniverse.glue_amalg p γ C Φ c

/-- The glued code is unique up to the extended code equality. -/
theorem glueCode_unique {X : (Ty.sheafUniverse Γ).V p γ} (hX : Fam.Amalg Φ X) :
    (Ty.sheafUniverse Γ).R (Γ.R_refl p γ) X (glueCode C Φ c) :=
  Ty.IsSheaf.sheafUniverse.amalg_unique Φ c hX

end Glue

/-! ## Decoding -/

/-- The generic decoding: the decoding of the generic code with descent data. -/
noncomputable def ElGeneric (Γ : Ctx K) : Ty (ext Γ (Ty.descentUniverse Γ)) :=
  ElDescent (var (Ty.descentUniverse Γ) : Tm (ext Γ (Ty.descentUniverse Γ)) (Ty.descentUniverse (ext Γ (Ty.descentUniverse Γ))))

/-- The generic decoding is a sheaf. -/
noncomputable def Ty.IsSheaf.elGeneric : (ElGeneric Γ).IsSheaf := Ty.IsSheaf.elDescent _

/-- The decoding of a glued code: the sheafified generic decoding at the code. -/
noncomputable def ElSheaf (T : Tm Γ (Ty.sheafUniverse Γ)) : Ty Γ := ElGlue (ElGeneric Γ) T

/-- The decoding of every glued code is a sheaf. -/
noncomputable def Ty.IsSheaf.elSheaf (T : Tm Γ (Ty.sheafUniverse Γ)) : (ElSheaf T).IsSheaf :=
  Ty.IsSheaf.elGlue (ElGeneric Γ) T

/-- The decoding of a code with descent data, as a glued code, is its decoding. -/
noncomputable def ElSheaf.toSheafUniverseIso (T : Tm Γ (Ty.descentUniverse Γ)) : Ty.Iso (ElSheaf (Tm.toSheafUniverse T)) (ElDescent T) :=
  ElGlue.etaIso (ElGeneric Γ) Ty.IsSheaf.elGeneric T

/-! ## The formers on embedded codes -/

/-- The Σ code of two codes with descent data, as a glued code, decodes to the Σ of the
decodings. -/
noncomputable def ElSheaf.sigmaIso (A : Tm Γ (Ty.descentUniverse Γ))
    (B : Tm (ext Γ (ElDescent A)) (Ty.descentUniverse (ext Γ (ElDescent A)))) :
    Ty.Iso (ElSheaf (Tm.toSheafUniverse (Tm.descentSigma A B))) (Ty.sigma (ElDescent A) (ElDescent B)) :=
  (ElSheaf.toSheafUniverseIso _).trans (ElDescent.descentSigmaIso A B)

/-- The identity code, as a glued code, decodes to the identity type. -/
noncomputable def ElSheaf.idIso (A : Tm Γ (Ty.descentUniverse Γ)) (x y : Tm Γ (ElDescent A)) :
    Ty.Iso (ElSheaf (Tm.toSheafUniverse (Tm.descentId A x y))) (Ty.id x y) :=
  (ElSheaf.toSheafUniverseIso _).trans (ElDescent.descentIdIso A x y)

section Pi

variable {K₀ : BasePreorder.{u}} [Topology (BasePreorder.lift K₀)] {Γ : Ctx (BasePreorder.lift K₀)}

/-- The Π code into a code with descent data, as a glued code, decodes to the Π of the
decodings (small preorders, as `Tm.descentPi`). -/
noncomputable def ElSheaf.piIso (a : Tm Γ (Ty.U Γ))
    (B : Tm (ext Γ (ElCode a)) (Ty.descentUniverse (ext Γ (ElCode a)))) :
    Ty.Iso (ElSheaf (Tm.toSheafUniverse (Tm.descentPi a B))) (Ty.pi (ElCode a) (ElDescent B)) :=
  (ElSheaf.toSheafUniverseIso _).trans (ElDescent.descentPiIso a B)

end Pi

end Sheaf
