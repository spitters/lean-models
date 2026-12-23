/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.UniverseCode

/-!
# The counit of the dependent plus construction at one element

For a family `B` of sheaves over a type `A`, the plus construction of `B` over the unit of an element `a₀` is isomorphic to `B` at
`a₀` (`pointCounitTo`, `pointCounitInv`). Here `a₀` is an element at one stage, not a section over the context.
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx K} {A : Ty Γ} {B : Ty (ext Γ A)}

section PtEta

variable {p : K.P} {γ : Γ.V p} (a₀ : A.V p γ)

/-- An element over the unit of `a₀`, as a family of `B` at `⟨γ, a₀⟩`. -/
def pointCounitFamily (Y : PlusDepEl B (plusUnit A a₀)) : Fam B (Γ := ext Γ A) ⟨γ, a₀⟩ Y.D :=
  fun t k m x' e => B.res (edge (Γ.R_refl t x'.1) (A.R_func (A.res_R e.fst a₀) e.snd))
    (Y.y t k m x'.1 e.fst)

theorem pointCounitFamily_compat (Y : PlusDepEl B (plusUnit A a₀)) : Fam.Compat (pointCounitFamily a₀ Y) :=
  fun t s k k' m m' x' x'' e e' =>
    B.R_trans (B.R_symm (B.res_R _ _))
      (B.R_trans (Y.c t s k k' m m' x'.1 x''.1 e.fst e'.fst) (B.res_R _ _))

/-- The family of restrictions of an element of `B` at `⟨γ, a₀⟩`, over the maximal cover. -/
def pointCounitInv (b : B.V p ⟨γ, a₀⟩) : PlusDepEl B (plusUnit A a₀) where
  D := Cover.top p
  π := fun _ _ m => m
  y := fun _ _ _ _ rt => B.res (edge rt (A.res_R rt a₀)) b
  c := fun _ _ _ _ _ _ _ _ _ rs =>
    B.R_div (edge rs (A.R_div rs (A.res_R _ a₀) (A.res_R _ a₀))) (B.res_R _ b)
      (B.res_R _ b)

variable (hB : B.IsSheaf)

/-- The amalgamation of an element over the unit of `a₀`: an element of `B` at `⟨γ, a₀⟩`. -/
def pointCounitTo (Y : PlusDepEl B (plusUnit A a₀)) : B.V p ⟨γ, a₀⟩ :=
  hB.glue p ⟨γ, a₀⟩ Y.D (pointCounitFamily a₀ Y) (pointCounitFamily_compat a₀ Y)

theorem pointCounit_inv_to (Y : PlusDepEl B (plusUnit A a₀)) :
    PlusDepR B (Γ.R_refl p γ) (pointCounitInv a₀ (pointCounitTo a₀ hB Y)) Y :=
  ⟨Sieve.top _, Sieve.top_dense _, fun t k _ _ mY γt rt _ =>
    B.R_trans (B.R_func (B.res_R _ _)
      (hB.glue_amalg p ⟨γ, a₀⟩ Y.D (pointCounitFamily a₀ Y) (pointCounitFamily_compat a₀ Y) t k mY
        ⟨γt, A.res rt a₀⟩ (edge rt (A.res_R rt _))))
      (B.R_symm (B.res_R _ _))⟩

theorem pointCounit_to_inv (b : B.V p ⟨γ, a₀⟩) :
    B.R ((ext Γ A).R_refl p ⟨γ, a₀⟩) (pointCounitTo a₀ hB (pointCounitInv a₀ b)) b :=
  B.R_symm (hB.amalg_unique (pointCounitFamily a₀ (pointCounitInv a₀ b))
    (pointCounitFamily_compat a₀ (pointCounitInv a₀ b)) fun _ _ _ _ _ => B.R_trans (B.res_R _ _) (B.res_R _ _))

end PtEta

section PtEtaR

variable {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
  {a₀ : A.V p γ} {a₁ : A.V q γ'} (ra : A.R r a₀ a₁)

theorem pointCounit_inv_R {b : B.V p ⟨γ, a₀⟩} {b' : B.V q ⟨γ', a₁⟩} (e : B.R (edge r ra) b b') :
    PlusDepR B r (pointCounitInv a₀ b) (pointCounitInv a₁ b') :=
  ⟨Sieve.top _, Sieve.top_dense _, fun _ _ _ _ _ _ _ _ =>
    B.R_func (B.res_R _ _) (B.R_trans e (B.res_R _ _))⟩

theorem pointCounit_to_R (hB : B.IsSheaf) {Y : PlusDepEl B (plusUnit A a₀)}
    {Z : PlusDepEl B (plusUnit A a₁)} (e : PlusDepR B r Y Z) :
    B.R (edge r ra) (pointCounitTo a₀ hB Y) (pointCounitTo a₁ hB Z) := by
  obtain ⟨T, hT, H⟩ := e
  refine hB.separated.R_of (edge r ra) (Sieve.and (Sieve.and T Z.D.sieve)
    (Sieve.res h Y.D.sieve)) ((hT.and Z.D.sieve_dense).and (Y.D.sieve_dense.res h)) ?_
  intro v kv mT xv ev b₁ b₂ hb₁ hb₂
  obtain ⟨⟨tv, ⟨mZ⟩⟩, ⟨mY⟩⟩ := mT
  have g₁ := hB.glue_amalg p ⟨γ, a₀⟩ Y.D (pointCounitFamily a₀ Y) (pointCounitFamily_compat a₀ Y) v _ mY xv
    ((ext Γ A).R_trans (edge r ra) ev)
  have g₂ := hB.glue_amalg q ⟨γ', a₁⟩ Z.D (pointCounitFamily a₁ Z) (pointCounitFamily_compat a₁ Z) v kv mZ xv ev
  have aa : A.R (Γ.R_refl v xv.1) (A.res (Γ.R_trans r ev.fst) a₀) (A.res ev.fst a₁) :=
    A.R_func (A.res_R _ _) (A.R_trans ra (A.res_R _ _))
  have hv := H v kv tv mY mZ xv.1 ev.fst aa
  exact B.R_trans (B.R_trans (B.R_func hb₁ g₁) (B.R_trans (B.R_symm (B.res_R _ _))
    (B.R_trans hv (B.res_R _ _)))) (B.R_func g₂ hb₂)

end PtEtaR

end SheafModel
