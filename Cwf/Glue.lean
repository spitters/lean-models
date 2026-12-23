/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Product

/-!
# The displayed layer: gluing a natural model along its global sections

For a natural model `B : CwF D`, `glueCwF B : CwF (glueCat B)` is the gluing of `B` along its
global-sections functor `Γ ↦ GlobalPt B Γ = D.Hom B.one Γ` into families of types:

* a context is a context `Γ` of `B` with a family of types `rel` over its global points;
* a morphism is a morphism of `B` with a map of the families over the points;
* a type of level `ℓ` over `(Γ, R)` is a type `A` of `B` over `Γ` with a family `rel γ r a` over
  the points `γ`, their witnesses `r : R γ` and the global elements `a` of `A[γ]` (`GlobalElt`); at
  level `0` the family is a family of subsingletons (`rel_prop`);
* a term is a term `t` of `B` with a witness of `rel γ r t[γ]` at every point;
* context extension is the extension of `B` with the `Σ` of the two families.

The binary relational model over `M₀`, `M₁` is the instance at the product `CwF.prod M₀ M₁`
(`relCwF`): its points are pairs of global points, its global elements pairs of global elements,
and its families are relations with values in types; a type of the base is a pair of a type of `M₀`
and a type of `M₁`. The unary case (gluing one model along its global sections) is `glueCwF` itself.
The first projection `glueProj B : CwF.Hom (glueCwF B) B` forgets the families; at the product
the two projections are its composites with the projections of the product.

Counterpart: Artin gluing of categories with families along the global-sections functor
(A. Kaposi, S. Huber, C. Sattler, *Gluing for type theory*, FSCD 2019), the relational model of
dependent type theory (R. Atkey, N. Ghani, P. Johann, *A relationally parametric model of
dependent type theory*, POPL 2014; J.-P. Bernardy, P. Jansson, R. Paterson, *Proofs for free*,
JFP 2012; C. Keller, M. Lasson, *Parametricity in an impredicative sort*, CSL 2012), here over
two arbitrary models and through their global elements. No `Classical.choice` is used.
-/

namespace Cwf

open Cwf

universe u v w

variable {D : Cat.{u, v}} (B : CwF.{u, v, w} D)

/-- The global points of a context. -/
abbrev GlobalPt (Γ : D.Obj) : Type v := D.Hom B.one Γ

/-- The global elements of a type at a point. -/
def GlobalElt {ℓ : Nat} {Γ : D.Obj} (A : B.Ty ℓ Γ) (γ : GlobalPt B Γ) : Type w :=
  {a : B.Tm ℓ B.one // B.tp a = B.subTy γ A}

/-- **A glued context**: a context of `B` and a family of types over its global points. -/
structure GCtx : Type (max u v (w + 1)) where
  /-- The context of `B`. -/
  base : D.Obj
  /-- The family over the points. -/
  rel : GlobalPt B base → Type w

variable {B}

/-- Transport of a witness along an equation of points. -/
def castWitness (Γ : GCtx B) {γ γ' : GlobalPt B Γ.base} (e : γ = γ') (r : Γ.rel γ) : Γ.rel γ' := e ▸ r

theorem castWitness_heq (Γ : GCtx B) {γ γ' : GlobalPt B Γ.base} (e : γ = γ') (r : Γ.rel γ) :
    HEq (castWitness Γ e r) r := by
  subst e
  rfl

variable (B)

/-- **A glued morphism**: a morphism of `B` and a map of the families. -/
structure GHom (Δ Γ : GCtx B) : Type (max v w) where
  /-- The morphism of `B`. -/
  base : D.Hom Δ.base Γ.base
  /-- The map of the families. -/
  rel : (δ : GlobalPt B Δ.base) → Δ.rel δ → Γ.rel (D.comp δ base)

variable {B}

theorem GHom.ext' {Δ Γ : GCtx B} {f g : GHom B Δ Γ} (h : f.base = g.base)
    (h' : ∀ δ r, HEq (f.rel δ r) (g.rel δ r)) : f = g := by
  obtain ⟨fb, fr⟩ := f
  obtain ⟨gb, gr⟩ := g
  cases h
  have : fr = gr := funext fun δ => funext fun r => eq_of_heq (h' δ r)
  subst this
  rfl

theorem GHom.rel_heq {Δ Γ : GCtx B} {f g : GHom B Δ Γ} (h : f = g) (δ : GlobalPt B Δ.base)
    (r : Δ.rel δ) : HEq (f.rel δ r) (g.rel δ r) := by
  subst h
  rfl

theorem rel_app_heq {Δ Γ : GCtx B} (f : GHom B Δ Γ) {δ δ' : GlobalPt B Δ.base} (e : δ = δ')
    {r : Δ.rel δ} {r' : Δ.rel δ'} (hr : HEq r r') : HEq (f.rel δ r) (f.rel δ' r') := by
  subst e
  cases hr
  rfl

variable (B)

/-- **The category of glued contexts.** -/
@[reducible] def glueCat : Cat.{max u v (w + 1), max v w} where
  Obj := GCtx B
  Hom := GHom B
  id Γ := ⟨D.id Γ.base, fun δ r => castWitness Γ (D.comp_id δ).symm r⟩
  comp f g := ⟨D.comp f.base g.base, fun δ r =>
    castWitness _ (D.assoc δ f.base g.base) (g.rel _ (f.rel δ r))⟩
  id_comp f := GHom.ext' (D.id_comp f.base) fun δ _ =>
    (castWitness_heq _ _ _).trans (rel_app_heq f (D.comp_id δ) (castWitness_heq _ _ _))
  comp_id f := GHom.ext' (D.comp_id f.base) fun _ _ =>
    (castWitness_heq _ _ _).trans (castWitness_heq _ _ _)
  assoc f g h := GHom.ext' (D.assoc f.base g.base h.base) fun δ _ =>
    (castWitness_heq _ _ _).trans <|
      (rel_app_heq h (D.assoc δ f.base g.base).symm (castWitness_heq _ _ _)).trans
        ((castWitness_heq _ _ _).trans (castWitness_heq _ _ _)).symm

/-! ## Types and terms -/

/-- **A glued type of level `ℓ`**: a type of `B` and a family over the points, their witnesses
and the global elements of the type; at level `0` a family of subsingletons. -/
structure GTy (ℓ : Nat) (Γ : GCtx B) : Type (max v (w + 1)) where
  /-- The type of `B`. -/
  base : B.Ty ℓ Γ.base
  /-- The family over the global elements. -/
  rel : (γ : GlobalPt B Γ.base) → Γ.rel γ → GlobalElt B base γ → Type w
  /-- At level `0` the family is a family of subsingletons. -/
  rel_prop : ℓ = 0 → ∀ γ r a, Subsingleton (rel γ r a)

variable {B}

theorem GTy.ext' {ℓ : Nat} {Γ : GCtx B} {A A' : GTy B ℓ Γ} (e : A.base = A'.base)
    (h : ∀ γ r (a : GlobalElt B A.base γ) (a' : GlobalElt B A'.base γ), a.1 = a'.1 →
      A.rel γ r a = A'.rel γ r a') : A = A' := by
  obtain ⟨b, R, hR⟩ := A
  obtain ⟨b', R', hR'⟩ := A'
  cases e
  have : R = R' := funext fun γ => funext fun r => funext fun a => h γ r a a rfl
  subst this
  rfl

/-- The family of a type respects equal points, witnesses and elements. -/
theorem GTy.rel_congr {ℓ : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) {γ γ' : GlobalPt B Γ.base} (e : γ = γ')
    {r : Γ.rel γ} {r' : Γ.rel γ'} (hr : HEq r r') {a : GlobalElt B A.base γ} {a' : GlobalElt B A.base γ'}
    (ha : a.1 = a'.1) : A.rel γ r a = A.rel γ' r' a' := by
  subst e
  cases hr
  obtain ⟨a, _⟩ := a
  obtain ⟨a', _⟩ := a'
  cases ha
  rfl

theorem GTy.rel_eq {ℓ : Nat} {Γ : GCtx B} {A A' : GTy B ℓ Γ} (h : A = A') (γ : GlobalPt B Γ.base)
    (r : Γ.rel γ) {a : GlobalElt B A.base γ} {a' : GlobalElt B A'.base γ} (ha : a.1 = a'.1) :
    A.rel γ r a = A'.rel γ r a' := by
  subst h
  exact A.rel_congr rfl HEq.rfl ha

variable (B)

/-- **A glued term**: its type, a term of `B` of the base type, and a witness of the family at
every point. -/
structure GTm (ℓ : Nat) (Γ : GCtx B) : Type (max v (w + 1)) where
  /-- The type. -/
  ty : GTy B ℓ Γ
  /-- The term of `B`. -/
  base : B.Tm ℓ Γ.base
  tp_base : B.tp base = ty.base
  /-- The witness at every point. -/
  rel : (γ : GlobalPt B Γ.base) → (r : Γ.rel γ) →
    ty.rel γ r ⟨B.subTm γ base, by rw [B.tp_subTm, tp_base]⟩

variable {B}

theorem GTm.ext' {ℓ : Nat} {Γ : GCtx B} {t t' : GTm B ℓ Γ} (h : t.ty = t'.ty)
    (hb : t.base = t'.base) (hr : ∀ γ r, HEq (t.rel γ r) (t'.rel γ r)) : t = t' := by
  obtain ⟨T, b, hb₀, R⟩ := t
  obtain ⟨T', b', hb₀', R'⟩ := t'
  cases h
  cases hb
  have : R = R' := funext fun γ => funext fun r => eq_of_heq (hr γ r)
  subst this
  rfl

theorem GTm.rel_heq {ℓ : Nat} {Γ : GCtx B} {t t' : GTm B ℓ Γ} (h : t = t') (γ : GlobalPt B Γ.base)
    (r : Γ.rel γ) : HEq (t.rel γ r) (t'.rel γ r) := by
  subst h
  rfl

theorem rel_app_heq' {ℓ : Nat} {Γ : GCtx B} (t : GTm B ℓ Γ) {γ γ' : GlobalPt B Γ.base} (e : γ = γ')
    {r : Γ.rel γ} {r' : Γ.rel γ'} (hr : HEq r r') : HEq (t.rel γ r) (t.rel γ' r') := by
  subst e
  cases hr
  rfl

/-- Substitution in glued types. -/
def gsubTy {ℓ : Nat} {Δ Γ : GCtx B} (σ : GHom B Δ Γ) (A : GTy B ℓ Γ) : GTy B ℓ Δ where
  base := B.subTy σ.base A.base
  rel δ r a := A.rel (D.comp δ σ.base) (σ.rel δ r) ⟨a.1, a.2.trans (B.subTy_comp _ _ _).symm⟩
  rel_prop h _ _ _ := A.rel_prop h _ _ _

theorem gsubTy_id {ℓ : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) :
    gsubTy ((glueCat B).id Γ) A = A :=
  GTy.ext' (B.subTy_id _) fun γ _ _ _ ha => A.rel_congr (D.comp_id γ) (castWitness_heq _ _ _) ha

theorem gsubTy_comp {ℓ : Nat} {Θ Δ Γ : GCtx B} (σ : GHom B Θ Δ) (τ : GHom B Δ Γ)
    (A : GTy B ℓ Γ) : gsubTy ((glueCat B).comp σ τ) A = gsubTy σ (gsubTy τ A) :=
  GTy.ext' (B.subTy_comp _ _ _) fun θ _ _ _ ha =>
    A.rel_congr (D.assoc θ σ.base τ.base).symm (castWitness_heq _ _ _) ha

/-- Transport of a witness along an equation of global elements. -/
def castRel {ℓ : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) {γ : GlobalPt B Γ.base} {r : Γ.rel γ}
    {a a' : GlobalElt B A.base γ} (e : a.1 = a'.1) (x : A.rel γ r a) : A.rel γ r a' :=
  cast (A.rel_congr rfl HEq.rfl e) x

theorem castRel_heq {ℓ : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) {γ : GlobalPt B Γ.base} {r : Γ.rel γ}
    {a a' : GlobalElt B A.base γ} (e : a.1 = a'.1) (x : A.rel γ r a) : HEq (castRel A e x) x :=
  cast_heq _ _

/-- Substitution in glued terms. -/
def gsubTm {ℓ : Nat} {Δ Γ : GCtx B} (σ : GHom B Δ Γ) (t : GTm B ℓ Γ) : GTm B ℓ Δ where
  ty := gsubTy σ t.ty
  base := B.subTm σ.base t.base
  tp_base := by rw [B.tp_subTm, t.tp_base]; rfl
  rel δ r := castRel t.ty (B.subTm_comp _ _ _) (t.rel (D.comp δ σ.base) (σ.rel δ r))

theorem gsubTm_id {ℓ : Nat} {Γ : GCtx B} (t : GTm B ℓ Γ) : gsubTm ((glueCat B).id Γ) t = t :=
  GTm.ext' (gsubTy_id t.ty) (B.subTm_id _) fun γ _ =>
    (castRel_heq _ (B.subTm_comp _ _ _) _).trans (rel_app_heq' t (D.comp_id γ) (castWitness_heq _ _ _))

theorem gsubTm_comp {ℓ : Nat} {Θ Δ Γ : GCtx B} (σ : GHom B Θ Δ) (τ : GHom B Δ Γ)
    (t : GTm B ℓ Γ) : gsubTm ((glueCat B).comp σ τ) t = gsubTm σ (gsubTm τ t) :=
  GTm.ext' (gsubTy_comp σ τ t.ty) (B.subTm_comp _ _ _) fun θ _ =>
    (castRel_heq _ (B.subTm_comp _ _ _) _).trans <|
      (rel_app_heq' t (D.assoc θ σ.base τ.base).symm (castWitness_heq _ _ _)).trans
        ((castRel_heq _ (B.subTm_comp _ _ _) _).trans (castRel_heq _ (B.subTm_comp _ _ _) _)).symm

/-! ## Context extension -/

/-- **Context extension**: the extension of `B`, with the `Σ` of the witness of the context and
the witness of the type at the generic element. -/
def gext {ℓ : Nat} (Γ : GCtx B) (A : GTy B ℓ Γ) : GCtx B where
  base := B.ext Γ.base A.base
  rel γ := Σ r : Γ.rel (D.comp γ (B.p A.base)),
    A.rel _ r ⟨B.subTm γ (B.q A.base), B.tp_subTm_q γ⟩

/-- The display map. -/
def gp {ℓ : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) : GHom B (gext Γ A) Γ :=
  ⟨B.p A.base, fun _ rr => rr.1⟩

/-- The generic term. -/
def gq {ℓ : Nat} {Γ : GCtx B} (A : GTy B ℓ Γ) : GTm B ℓ (gext Γ A) :=
  ⟨gsubTy (gp A) A, B.q A.base, B.tp_q _, fun _ rr => rr.2⟩

theorem gext_rel_heq {ℓ : Nat} {Γ : GCtx B} {A : GTy B ℓ Γ} {γ γ' : GlobalPt B (gext Γ A).base}
    (e : γ = γ') {x : (gext Γ A).rel γ} {x' : (gext Γ A).rel γ'} (h₁ : HEq x.1 x'.1)
    (h₂ : HEq x.2 x'.2) : HEq x x' := by
  subst e
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨x₁', x₂'⟩ := x'
  cases h₁
  cases h₂
  rfl

section Pair

variable {ℓ : Nat} {Δ Γ : GCtx B} {A : GTy B ℓ Γ} (σ : GHom B Δ Γ) (a : GTm B ℓ Δ)
  (h : a.ty = gsubTy σ A)

include h

theorem gpair_tp : B.tp a.base = B.subTy σ.base A.base := a.tp_base.trans (congrArg GTy.base h)

theorem gpair_pt (δ : GlobalPt B Δ.base) :
    D.comp δ σ.base = D.comp (D.comp δ (B.pair σ.base a.base (gpair_tp σ a h))) (B.p A.base) := by
  rw [D.assoc, B.p_pair]

theorem gpair_rel (δ : GlobalPt B Δ.base) (r : Δ.rel δ) :
    a.ty.rel δ r ⟨B.subTm δ a.base, by rw [B.tp_subTm, a.tp_base]⟩ =
      A.rel (D.comp (D.comp δ (B.pair σ.base a.base (gpair_tp σ a h))) (B.p A.base))
        (castWitness Γ (gpair_pt σ a h δ) (σ.rel δ r))
        ⟨B.subTm (D.comp δ (B.pair σ.base a.base (gpair_tp σ a h))) (B.q A.base),
          B.tp_subTm_q _⟩ :=
  (GTy.rel_eq h δ r (a' := ⟨B.subTm δ a.base, by rw [B.tp_subTm, a.tp_base, h]⟩) rfl).trans
    (A.rel_congr (gpair_pt σ a h δ) (castWitness_heq _ _ _).symm
      ((B.subTm_comp _ _ _).trans (congrArg (B.subTm δ) (B.q_pair _ _ _))).symm)

/-- **The pairing** of a glued morphism and a glued term. -/
def gpair : GHom B Δ (gext Γ A) where
  base := B.pair σ.base a.base (gpair_tp σ a h)
  rel δ r := ⟨castWitness Γ (gpair_pt σ a h δ) (σ.rel δ r), cast (gpair_rel σ a h δ r) (a.rel δ r)⟩

end Pair

variable (B)

/-- **The glued natural model** of `B` along its global sections. -/
@[reducible] def glueCwF : CwF.{max u v (w + 1), max v w, max v (w + 1)} (glueCat B) where
  one := ⟨B.one, fun _ => PUnit⟩
  bang X := ⟨B.bang X.base, fun _ _ => PUnit.unit⟩
  bang_unique f := GHom.ext' (B.bang_unique _) fun _ _ => heq_of_eq (Subsingleton.elim _ _)
  Ty := GTy B
  subTy σ A := gsubTy σ A
  subTy_id := gsubTy_id
  subTy_comp := gsubTy_comp
  Tm := GTm B
  subTm σ t := gsubTm σ t
  subTm_id := gsubTm_id
  subTm_comp := gsubTm_comp
  tp t := t.ty
  tp_subTm _ _ := rfl
  ext Γ A := gext Γ A
  p A := gp A
  q A := gq A
  tp_q _ := rfl
  pair σ a h := gpair σ a h
  p_pair σ a h := GHom.ext' (B.p_pair _ _ _) fun _ _ => (castWitness_heq _ _ _).trans (castWitness_heq _ _ _)
  q_pair σ a h := GTm.ext' (by
      show gsubTy (gpair σ a h) (gsubTy (gp _) _) = a.ty
      rw [← gsubTy_comp]
      exact (congrArg (fun τ => gsubTy τ _) (GHom.ext' (B.p_pair _ _ _) fun _ _ =>
        (castWitness_heq _ _ _).trans (castWitness_heq _ _ _))).trans h.symm)
    (B.q_pair _ _ _) fun _ _ => (castRel_heq _ (B.subTm_comp _ _ _) _).trans (cast_heq _ _)
  hom_ext τ τ' h₁ h₂ := by
    have eb : τ.base = τ'.base :=
      B.hom_ext _ _ (congrArg GHom.base h₁) (congrArg GTm.base h₂)
    refine GHom.ext' eb fun δ r => gext_rel_heq (congrArg (D.comp δ) eb) ?_ ?_
    · exact ((castWitness_heq _ _ _).symm.trans (GHom.rel_heq h₁ δ r)).trans (castWitness_heq _ _ _)
    · exact ((castRel_heq _ (B.subTm_comp _ _ _) _).symm.trans (GTm.rel_heq h₂ δ r)).trans
        (castRel_heq _ (B.subTm_comp _ _ _) _)

/-! ## The projection -/

/-- The functor forgetting the families. -/
@[reducible] def glueBaseFunctor : Cat.Functor (glueCat B) D where
  obj Γ := Γ.base
  map f := f.base
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The projection of the glued model to `B`**, a strict morphism of natural models:
it forgets the families. -/
def glueProj : CwF.Hom (glueCwF B) B where
  F := glueBaseFunctor B
  ty A := A.base
  tm t := t.base
  ty_sub _ _ := rfl
  tm_sub _ _ := rfl
  tp_tm t := t.tp_base
  oneInv := D.id B.one
  oneInv_bang := (B.bang_unique _).trans (B.bang_unique _).symm
  bang_oneInv := (B.bang_unique _).trans (B.bang_unique _).symm
  extInv A := D.id (B.ext _ A.base)
  extInv_cmp A := (D.id_comp _).trans (B.pair_p_q A.base)
  cmp_extInv A := (D.comp_id _).trans (B.pair_p_q A.base)

/-! ## The binary relational model -/

section Rel

variable {C₀ : Cat.{u, v}} {C₁ : Cat.{u, v}} (M₀ : CwF.{u, v, w} C₀) (M₁ : CwF.{u, v, w} C₁)

/-- **The relational natural model of `M₀` and `M₁`**: the glued model of their product. A
context is a pair of contexts with a relation (a family of types) on pairs of global points; a
type of level `ℓ` is a pair of types with a relation on related points and pairs of global
elements. -/
abbrev relCwF := glueCwF (CwF.prod M₀ M₁)

/-- The first projection of the relational model. -/
def relFst : CwF.Hom (relCwF M₀ M₁) M₀ :=
  CwF.Hom.comp (glueProj (CwF.prod M₀ M₁))
    (CwF.prodFst M₀ M₁)

/-- The second projection of the relational model. -/
def relSnd : CwF.Hom (relCwF M₀ M₁) M₁ :=
  CwF.Hom.comp (glueProj (CwF.prod M₀ M₁))
    (CwF.prodSnd M₀ M₁)

end Rel

end Cwf
