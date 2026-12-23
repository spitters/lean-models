/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Classifier
import Sheaf.PresheafUniverseSigma
import Sheaf.PresheafUniverseIdentity
import Sheaf.PresheafUniversePi

/-!
# Codes of sheaves

The sheaf condition is local: a type over `Γ` is a sheaf when its pullbacks along the maps `yoTo γ : yo p → Γ` are
(`Ty.IsSheaf.ofLocal`). So a presheaf of codes on the stages below `p` can carry its sheaf structure as data: a
`DescentCode` is a presheaf of codes with a sheaf structure on its decoding over `yo p`, as in T. Coquand, F. Ruch and
C. Sattler, *Constructive sheaf models of type theory*, 2021. They form the universe `Ty.descentUniverse`, in which two codes
are related when the underlying presheaves of codes are. This universe is not itself a sheaf; see `Sheaf.Universe`.

* `Ty.IsSheaf.elDescent`: the decoding `ElDescent T` of every term is a sheaf.
* `Tm.descentSigma`, `Tm.descentId`, `Tm.descentPi`: the universe is closed under `Σ`, identity types and, over a small
  preorder, `Π` from a presheaf into a sheaf.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid CodedSetoid CodedSetoid.carrier CodedSetoid.code)
open Sheaf.Code

/-! ## The sheaf condition is local -/

section Local

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx K}

/-- The map from the representable of `p` that sends a stage below `p` to the chosen restriction
of `γ`. -/
def yoTo {p : K.P} (γ : Γ.V p) : Hom (yo p) Γ where
  map := fun _ k => Γ.res k.down.down γ
  rel := fun {_ _ h'} {k k'} _ =>
    Ctx.res_edge Γ k.down.down h' k'.down.down (Γ.res_R _ γ) (Γ.res_R _ γ)

/-- The map between representables given by an arrow. -/
def yoMap {p q : K.P} (h : K.le q p) : Hom (yo q) (yo p) where
  map := fun _ k => ⟨⟨K.trans k.down.down h⟩⟩
  rel := fun _ => trivial

/-- The top element of a representable. -/
abbrev yoTop (p : K.P) : (yo (K := K) p).V p := ⟨⟨K.refl p⟩⟩

variable {A : Ty Γ}

/-- A type whose pullbacks to all representables are sheaves is a sheaf. -/
def Ty.IsSheaf.ofLocal (H : ∀ p (γ : Γ.V p), (A.sub (yoTo γ)).IsSheaf) : A.IsSheaf where
  separated := by
    intro p γ S hS a b Hab
    have e₀ : Γ.R (K.refl p) γ (Γ.res (K.refl p) γ) := Γ.res_R _ γ
    have h₀ := (H p γ).separated p (yoTop p) S hS (A.res e₀ a) (A.res e₀ b)
      (fun q h m k' _ a' b' ha hb =>
        Hab q h m (Γ.res k'.down.down γ) (Γ.res_R _ γ) a' b'
          (A.R_trans (A.res_R e₀ a) ha) (A.R_trans (A.res_R e₀ b) hb))
    exact A.R_trans (A.R_trans (A.res_R e₀ a) h₀) (A.R_symm (A.res_R e₀ b))
  glue := fun p γ C x c =>
    A.res (Γ.R_func (Γ.res_R (K.refl p) γ) (Γ.R_refl p γ))
      ((H p γ).glue p (yoTop p) C (fun q h m _ _ => x q h m (Γ.res h γ) (Γ.res_R h γ))
        (fun q s h h' m m' _ _ _ e' =>
          c q s h h' m m' (Γ.res h γ) (Γ.res (K.trans h' h) γ) (Γ.res_R h γ) ((yoTo γ).rel e')))
  glue_amalg := by
    intro p γ C x c q h m γ' r
    have e₁ : Γ.R (K.refl p) (Γ.res (K.refl p) γ) γ :=
      Γ.R_func (Γ.res_R (K.refl p) γ) (Γ.R_refl p γ)
    have a₀ := (H p γ).glue_amalg p (yoTop p) C
      (fun q h m _ _ => x q h m (Γ.res h γ) (Γ.res_R h γ))
      (fun q s h h' m m' _ _ _ e' =>
        c q s h h' m m' (Γ.res h γ) (Γ.res (K.trans h' h) γ) (Γ.res_R h γ) ((yoTo γ).rel e'))
      q h m ⟨⟨h⟩⟩ trivial
    exact A.R_trans (A.R_trans (A.R_symm (A.res_R e₁ _)) a₀)
      (c q q h (K.refl q) m m (Γ.res h γ) γ' (Γ.res_R h γ) (Γ.R_func (Γ.res_R h γ) r))

/-- The inverse of an isomorphism of types. -/
def Ty.Iso.symm {B : Ty Γ} (i : Ty.Iso A B) : Ty.Iso B A where
  to := i.inv
  inv := i.to
  to_R := i.inv_R
  inv_R := i.to_R
  inv_to := i.to_inv
  to_inv := i.inv_to

end Local

/-! ## Casts as isomorphisms of decodings -/

section Cast

variable {K : BasePreorder.{u + 1}} {Γ : Ctx K} {a b : Tm Γ (Ty.U Γ)}

/-- The cast of an element of `ElCode a` along an identity of the universe. -/
noncomputable def elCodeCast (e : Tm Γ (Ty.id a b)) (p : K.P) (γ : Γ.V p) (x : (ElCode a).V p γ) :
    (ElCode b).V p γ :=
  have e₀ : CodeEq (a.cd p γ) (b.cd p γ) := (e.V p γ).down.down.1 p (K.refl p)
  ⟨⟨coe _ _ e₀ x.down.1, rel_right e₀ (coe_rel _ _ e₀ x.down.2)⟩⟩

theorem elCodeCast_R (e : Tm Γ (Ty.id a b)) {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q}
    (r : Γ.R h γ γ') {x : (ElCode a).V p γ} {y : (ElCode a).V q γ'} (H : (ElCode a).R r x y) :
    (ElCode b).R r (elCodeCast e p γ x) (elCodeCast e q γ' y) := by
  have ep := (e.V p γ).down.down
  have eq' := (e.V q γ').down.down
  have c₁ : CodeRel _ _ x.down.1 (coe _ _ (ep.1 p (K.refl p)) x.down.1) :=
    coe_rel _ _ (ep.1 p (K.refl p)) x.down.2
  have n := ep.2 p q (K.refl p) h _ _ c₁
  have c₂ := coe_rel _ _ (eq'.1 q (K.refl q)) y.down.2
  exact rel_trans (eq_symm (ep.1 q h)) (eq_trans (a.cd_eq r) (eq'.1 q (K.refl q)))
    (rel_symm (ep.1 q h) n)
    (rel_trans (a.cd_eq r) (eq'.1 q (K.refl q)) H c₂)

theorem elCodeCast_back (e : Tm Γ (Ty.id a b)) (e' : Tm Γ (Ty.id b a)) (p : K.P) (γ : Γ.V p)
    (x : (ElCode a).V p γ) :
    (ElCode a).R (Γ.R_refl p γ) (elCodeCast e' p γ (elCodeCast e p γ x)) x := by
  have e₀ : CodeEq (a.cd p γ) (b.cd p γ) := (e.V p γ).down.down.1 p (K.refl p)
  have e₁ : CodeEq (b.cd p γ) (a.cd p γ) := (e'.V p γ).down.down.1 p (K.refl p)
  have hx := x.down.2
  have k := coe_trans e₀ e₁ (eq_trans e₀ e₁) hx
  have cr := coe_refl (eq_trans e₀ e₁) hx
  have hy := (elCodeCast e' p γ (elCodeCast e p γ x)).down.2
  exact rel_trans (a.cd p γ).2.2 (a.cd p γ).2.2 ((a.V p γ).ρ_refl p (K.refl p) hy)
    (rel_trans (a.cd p γ).2.2 (a.cd p γ).2.2 k cr)

/-- An identity of the universe gives an isomorphism of the decodings, by casts. -/
noncomputable def ElCode.isoOfId (e : Tm Γ (Ty.id a b)) : Ty.Iso (ElCode a) (ElCode b) where
  to := elCodeCast e
  inv := elCodeCast (Tm.idSymm e)
  to_R := elCodeCast_R e
  inv_R := elCodeCast_R (Tm.idSymm e)
  inv_to := elCodeCast_back e (Tm.idSymm e)
  to_inv := elCodeCast_back (Tm.idSymm e) e

end Cast

/-! ## Codes with descent data -/

section descentUniverse

variable {K : BasePreorder.{u + 1}} [Topology K] {Γ : Ctx K}

/-- A presheaf of codes over the stages below `p`, as a term of the universe over the
representable of `p`. -/
def Tm.taut {p : K.P} (F : CodePresheaf K p) : Tm (yo p) (Ty.U (yo p)) where
  V := fun _ k => CodePresheaf.res k.down.down F
  R := fun {_ _ h'} {k _} _ => CodePresheaf.Rel_res h' (CodePresheaf.res k.down.down F)

/-- The pullback of a term of the universe to a representable is the presheaf of codes of its
value there, as an identity of the model. -/
def tautId (T : Tm Γ (Ty.U Γ)) {p : K.P} (γ : Γ.V p) :
    Tm (yo p) (Ty.id (T.sub (yoTo γ)) (Tm.taut (T.V p γ))) where
  V := fun _ k => ⟨⟨CodePresheaf.Rel_func (T.R (Γ.res_R k.down.down γ))
    (CodePresheaf.Rel_res k.down.down (T.V p γ))⟩⟩
  R := fun _ => trivial

/-- A presheaf of codes with descent data: the amalgamation of compatible families of its
elements, as a sheaf structure on its decoding over the representable. -/
structure DescentCode (K : BasePreorder.{u + 1}) [Topology K] (p : K.P) : Type (u + 1) where
  /-- The presheaf of codes. -/
  F : CodePresheaf K p
  /-- The descent data. -/
  D : (ElCode (Tm.taut F)).IsSheaf

/-- The restriction of a code with descent data. -/
noncomputable def DescentCode.res {p q : K.P} (h : K.le q p) (X : DescentCode K p) : DescentCode K q :=
  ⟨CodePresheaf.res h X.F, X.D.sub (yoMap h)⟩

/-- The universe of sheaves: presheaves of codes with descent data. -/
noncomputable def Ty.descentUniverse (Γ : Ctx K) : Ty Γ where
  V := fun p _ => DescentCode K p
  R := fun {_ _ h _ _} _ X Y => CodePresheaf.Rel h X.F Y.F
  R_refl := fun _ _ X => CodePresheaf.Rel_refl X.F
  R_symm := fun H => CodePresheaf.Rel_symm H
  R_trans := fun H₁ H₂ => CodePresheaf.Rel_trans H₁ H₂
  res := fun {_ _ h _ _} _ X => DescentCode.res h X
  res_R := fun {_ _ h _ _} _ X => CodePresheaf.Rel_res h X.F
  R_func := fun H₁ H₂ => CodePresheaf.Rel_func H₁ H₂

/-- The underlying term of the universe of presheaves. -/
def Tm.descentCode (T : Tm Γ (Ty.descentUniverse Γ)) : Tm Γ (Ty.U Γ) where
  V := fun p γ => (T.V p γ).F
  R := fun r => T.R r

/-- The decoding of a code with descent data. -/
noncomputable abbrev ElDescent (T : Tm Γ (Ty.descentUniverse Γ)) : Ty Γ := ElCode (Tm.descentCode T)

/-- The decoding of a code with descent data is a sheaf. -/
noncomputable def Ty.IsSheaf.elDescent (T : Tm Γ (Ty.descentUniverse Γ)) : (ElDescent T).IsSheaf :=
  Ty.IsSheaf.ofLocal fun p γ =>
    Ty.IsSheaf.ofIso (ElCode.isoOfId (Tm.idSymm (tautId (Tm.descentCode T) γ))) (T.V p γ).D

/-- A term of the universe whose decoding is a sheaf, as a code with descent data. -/
noncomputable def Tm.toDescentUniverse (T : Tm Γ (Ty.U Γ)) (hT : (ElCode T).IsSheaf) : Tm Γ (Ty.descentUniverse Γ) where
  V := fun p γ => ⟨T.V p γ, Ty.IsSheaf.ofIso (ElCode.isoOfId (tautId T γ)) (hT.sub (yoTo γ))⟩
  R := fun r => T.R r

/-! ## Closure under the formers -/

/-- The Σ code of two codes with descent data. -/
noncomputable def Tm.descentSigma (A : Tm Γ (Ty.descentUniverse Γ))
    (B : Tm (ext Γ (ElDescent A)) (Ty.descentUniverse (ext Γ (ElDescent A)))) : Tm Γ (Ty.descentUniverse Γ) :=
  Tm.toDescentUniverse (Tm.codeSigma (Tm.descentCode A) (Tm.descentCode B))
    (Ty.IsSheaf.ofIso (ElCode.codeSigmaIso _ _).symm
      (Ty.IsSheaf.sigma (Ty.IsSheaf.elDescent A) (Ty.IsSheaf.elDescent B)))

/-- Its decoding is the Σ of the decodings. -/
noncomputable def ElDescent.descentSigmaIso (A : Tm Γ (Ty.descentUniverse Γ))
    (B : Tm (ext Γ (ElDescent A)) (Ty.descentUniverse (ext Γ (ElDescent A)))) :
    Ty.Iso (ElDescent (Tm.descentSigma A B)) (Ty.sigma (ElDescent A) (ElDescent B)) :=
  ElCode.codeSigmaIso _ _

/-- The identity code of two elements of a code with descent data. -/
noncomputable def Tm.descentId (A : Tm Γ (Ty.descentUniverse Γ)) (x y : Tm Γ (ElDescent A)) : Tm Γ (Ty.descentUniverse Γ) :=
  Tm.toDescentUniverse (Tm.codeId x y)
    (Ty.IsSheaf.ofIso (ElCode.codeIdIso x y).symm (Ty.IsSheaf.id (Ty.IsSheaf.elDescent A).separated x y))

/-- Its decoding is the identity type. -/
noncomputable def ElDescent.descentIdIso (A : Tm Γ (Ty.descentUniverse Γ)) (x y : Tm Γ (ElDescent A)) :
    Ty.Iso (ElDescent (Tm.descentId A x y)) (Ty.id x y) :=
  ElCode.codeIdIso x y

end descentUniverse

section UShPi

variable {K₀ : BasePreorder.{u}} [Topology (BasePreorder.lift K₀)] {Γ : Ctx (BasePreorder.lift K₀)}

/-- The Π code into a code with descent data (any domain code), over a small preorder. -/
noncomputable def Tm.descentPi (a : Tm Γ (Ty.U Γ))
    (B : Tm (ext Γ (ElCode a)) (Ty.descentUniverse (ext Γ (ElCode a)))) : Tm Γ (Ty.descentUniverse Γ) :=
  Tm.toDescentUniverse (Tm.codePi a (Tm.descentCode B))
    (Ty.IsSheaf.ofIso (ElCode.codePiIso _ _).symm (Ty.IsSheaf.pi (Ty.IsSheaf.elDescent B)))

/-- Its decoding is the Π of the decodings. -/
noncomputable def ElDescent.descentPiIso (a : Tm Γ (Ty.U Γ))
    (B : Tm (ext Γ (ElCode a)) (Ty.descentUniverse (ext Γ (ElCode a)))) :
    Ty.Iso (ElDescent (Tm.descentPi a B)) (Ty.pi (ElCode a) (ElDescent B)) :=
  ElCode.codePiIso _ _

end UShPi

end Sheaf
