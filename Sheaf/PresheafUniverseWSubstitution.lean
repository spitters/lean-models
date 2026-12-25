/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.PresheafUniverseWPresheaf

/-!
# The codes of the universe of presheaves are stable under substitution

For a substitution `σ : Hom Δ Γ` the universe and the decoding are stable by `rfl`: `(Ty.U Γ).sub σ = Ty.U Δ` and
`ElCode (T.sub σ) = (ElCode T).sub σ`. So the substituted data of a code former have the types the former expects, with no
transport (`Tm.subU`, `liftEl`, `Tm.subSrc` are `Tm.sub` and `lift` with these types).

The codes of the dependent sum, the dependent product and the indexed W-type are stable under substitution as an equality
of the universe: at every stage and element `δ` of `Δ` the presheaf of codes of the former of the substituted data at `δ`
and the presheaf of codes of the former at `σ δ` are related by `CodePresheaf.Rel`: equal codes at every later stage, and
restriction functions that commute with the relations of the codes.

* `codeSigma_sub`, `codePi_sub`, `codeW_sub`: the three statements; `codeSigma_sub_R`, `codePi_sub_R`, `codeW_sub_R` state
  them for `Tm.sub` and the relation of `Ty.U` along the reflexive edge.
* `wCodeAt_sub_eq`: the codes of the trees over `Δ` and over `Γ` are equal, at a point of `Δ` and a point of `Γ` related
  to its image; for the identity substitution this is `wCodeAt_eq`.

These are not `rfl`: the code at a later stage is formed at the chosen restriction of the element of the context, and for
the W-type the indices of the trees are stages below with elements at the chosen restrictions. A substitution commutes with
the chosen restrictions only up to the relation of `Γ`, so the two codes are formed at different points of `Γ`.

## The proof

The mapping cylinder `cyl σ` of `σ` has the points of `Δ` and the points of `Γ`, the relation of `Γ` between their images,
and the chosen restrictions of `Δ` and of `Γ`. The inclusions `cylIn σ` of `Δ` and `cylBase σ` of `Γ` commute with the chosen
restrictions by `rfl`, the projection `cylOut σ` to `Γ` is a substitution, and a point of `Δ` is related in the cylinder to
its image (`cyl_edge`). A code former applied to the data substituted along `cylOut σ` is a term of the universe over the
cylinder, so its values at a point of `Δ` and at its image are related.

* For the dependent sum and product the values of that term at the points of `Δ` and of `Γ` are, by `rfl`, the values of
  the formers over `Δ` and over `Γ`: the codes mention the context only through its chosen restrictions. This is the proof.
* The code of the W-type also contains the relation of the context, in the relations of restriction of the shapes and the
  positions (`shRst`, `posRst`), and the relation of the cylinder between two points of `Δ` is that of `Γ` between their
  images, which is coarser than that of `Δ`. On the points that occur, restrictions of one point of `Δ`, the two agree
  (`idxRst_fine`, `shRst_fine`, `posRst_fine`). So the code over `Δ` equals the code over the cylinder at the same point
  (`wCodeAt_cylIn_eq`, by `Code.IWEq.congr_right`), their relations are the same (`wCodeAt_cylIn_rel`), and the restriction
  functions agree up to them (`WRst.res_cylIn`); this is `codeW_cylIn`. At the points of `Γ` the code over the cylinder is
  the code over `Γ` by `rfl`.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid CodedSetoid CodedSetoid.carrier CodedSetoid.code)
open Sheaf.Code

/-! ## The mapping cylinder of a substitution -/

section Cylinder

variable {K : BasePreorder.{u}} {Δ Γ : Ctx K} (σ : Hom Δ Γ)

/-- The map of the points of the mapping cylinder to `Γ`: `σ` on the points of `Δ`, the identity on those of `Γ`. -/
def cylPt (p : K.P) : Δ.V p ⊕ Γ.V p → Γ.V p
  | .inl d => σ.map p d
  | .inr g => g

/-- The chosen restriction of the mapping cylinder: that of `Δ` and that of `Γ`. -/
def cylRes {p q : K.P} (h : K.le q p) : Δ.V p ⊕ Γ.V p → Δ.V q ⊕ Γ.V q
  | .inl d => .inl (Δ.res h d)
  | .inr g => .inr (Γ.res h g)

theorem cylRes_R {p q : K.P} (h : K.le q p) :
    ∀ x : Δ.V p ⊕ Γ.V p, Γ.R h (cylPt σ p x) (cylPt σ q (cylRes h x))
  | .inl d => σ.rel (Δ.res_R h d)
  | .inr g => Γ.res_R h g

/-- The mapping cylinder of a substitution `σ : Δ → Γ`: the points of `Δ` and of `Γ`, with the relation of `Γ` between
their images in `Γ`, and the chosen restrictions of `Δ` and of `Γ`. -/
def cyl : Ctx K where
  V := fun p => Δ.V p ⊕ Γ.V p
  R := fun {p q} h x y => Γ.R h (cylPt σ p x) (cylPt σ q y)
  R_refl := fun p x => Γ.R_refl p (cylPt σ p x)
  R_symm := fun e => Γ.R_symm e
  R_trans := fun e e' => Γ.R_trans e e'
  res := fun h x => cylRes h x
  res_R := fun h x => cylRes_R σ h x
  R_func := fun e e' => Γ.R_func e e'

/-- The inclusion of `Δ` in the mapping cylinder. It commutes with the chosen restrictions. -/
def cylIn : Hom Δ (cyl σ) where
  map := fun _ d => .inl d
  rel := fun e => σ.rel e

/-- The inclusion of `Γ` in the mapping cylinder. It commutes with the chosen restrictions, and the relation of the
cylinder between two of its values is the relation of `Γ`. -/
def cylBase : Hom Γ (cyl σ) where
  map := fun _ g => .inr g
  rel := fun e => e

/-- The projection of the mapping cylinder to `Γ`. -/
def cylOut : Hom (cyl σ) Γ where
  map := cylPt σ
  rel := fun e => e

theorem cylOut_cylIn : (cylOut σ).comp (cylIn σ) = σ := rfl

theorem cylOut_cylBase : (cylOut σ).comp (cylBase σ) = Hom.id Γ := rfl

/-- In the mapping cylinder a point of `Δ` is related to its image in `Γ`. -/
theorem cyl_edge (p : K.P) (d : Δ.V p) : (cyl σ).R (K.refl p) (.inl d) (.inr (σ.map p d)) :=
  Γ.R_refl p (σ.map p d)

end Cylinder

/-! ## Substitution in terms of the universe -/

section SubU

variable {K : BasePreorder.{u + 1}} {Δ Γ : Ctx K}

/-- The universe is stable under substitution by `rfl`. -/
example (σ : Hom Δ Γ) : (Ty.U Γ).sub σ = Ty.U Δ := rfl

/-- Substitution in a term of the universe: `Tm.sub`, with the universe of `Δ` as its type. -/
abbrev Tm.subU (T : Tm Γ (Ty.U Γ)) (σ : Hom Δ Γ) : Tm Δ (Ty.U Δ) := T.sub σ

/-- The decoding is stable under substitution by `rfl`. -/
example (T : Tm Γ (Ty.U Γ)) (σ : Hom Δ Γ) : ElCode (T.subU σ) = (ElCode T).sub σ := rfl

example (T : Tm Γ (Ty.U Γ)) (σ : Hom Δ Γ) : ElCode (T.sub σ) = (ElCode T).sub σ := rfl

/-- The lifting of a substitution to the extension by a decoding. -/
noncomputable abbrev liftEl (σ : Hom Δ Γ) (T : Tm Γ (Ty.U Γ)) : Hom (ext Δ (ElCode (T.subU σ))) (ext Γ (ElCode T)) :=
  lift σ (ElCode T)

/-- **The code of the dependent sum is stable under substitution**, as an equality of the universe. -/
theorem codeSigma_sub (a : Tm Γ (Ty.U Γ)) (b : Tm (ext Γ (ElCode a)) (Ty.U (ext Γ (ElCode a)))) (σ : Hom Δ Γ)
    (p : K.P) (δ : Δ.V p) :
    CodePresheaf.Rel (K.refl p) ((Tm.codeSigma (a.subU σ) (b.subU (liftEl σ a))).V p δ)
      ((Tm.codeSigma a b).V p (σ.map p δ)) :=
  (Tm.codeSigma (a.subU (cylOut σ)) (b.subU (liftEl (cylOut σ) a))).R (cyl_edge σ p δ)

/-- The same statement for the substitutions `Tm.sub`, as the relation of the universe along the reflexive edge. -/
theorem codeSigma_sub_R (a : Tm Γ (Ty.U Γ)) (b : Tm (ext Γ (ElCode a)) (Ty.U (ext Γ (ElCode a)))) (σ : Hom Δ Γ)
    (p : K.P) (δ : Δ.V p) :
    (Ty.U Δ).R (Δ.R_refl p δ) ((Tm.codeSigma (a.sub σ) (b.sub (lift σ (ElCode a)))).V p δ)
      ((Tm.codeSigma a b).V p (σ.map p δ)) :=
  codeSigma_sub a b σ p δ

end SubU

section Pi

variable {K₀ : BasePreorder.{u}} {Δ Γ : Ctx (BasePreorder.lift K₀)}

/-- **The code of the dependent product is stable under substitution**, as an equality of the universe. -/
theorem codePi_sub (a : Tm Γ (Ty.U Γ)) (b : Tm (ext Γ (ElCode a)) (Ty.U (ext Γ (ElCode a)))) (σ : Hom Δ Γ)
    (p : (BasePreorder.lift K₀).P) (δ : Δ.V p) :
    CodePresheaf.Rel ((BasePreorder.lift K₀).refl p) ((Tm.codePi (a.subU σ) (b.subU (liftEl σ a))).V p δ)
      ((Tm.codePi a b).V p (σ.map p δ)) :=
  (Tm.codePi (a.subU (cylOut σ)) (b.subU (liftEl (cylOut σ) a))).R (cyl_edge σ p δ)

/-- The same statement for the substitutions `Tm.sub`, as the relation of the universe along the reflexive edge. -/
theorem codePi_sub_R (a : Tm Γ (Ty.U Γ)) (b : Tm (ext Γ (ElCode a)) (Ty.U (ext Γ (ElCode a)))) (σ : Hom Δ Γ)
    (p : (BasePreorder.lift K₀).P) (δ : Δ.V p) :
    (Ty.U Δ).R (Δ.R_refl p δ) ((Tm.codePi (a.sub σ) (b.sub (lift σ (ElCode a)))).V p δ)
      ((Tm.codePi a b).V p (σ.map p δ)) :=
  codePi_sub a b σ p δ

end Pi

/-! ## A change of the relations of restriction of a code of trees -/

section Congr

variable {S S' : Type u} {sc : Code S} {sc' : Code S'} {A : S → Type u} {A' : S' → Type u}
  {D : ∀ s, A s → Prop} {D' : ∀ s, A' s → Prop} {B : ∀ s (x : A s), D s x → Type u}
  {B' : ∀ s (x : A' s), D' s x → Type u} {a : ∀ s, Code (A s)} {a' : ∀ s, Code (A' s)}
  {b : ∀ s x (d : D s x), Code (B s x d)} {b' : ∀ s x (d : D' s x), Code (B' s x d)}
  {E : ∀ s x (d : D s x), B s x d → Prop} {E' : ∀ s x (d : D' s x), B' s x d → Prop}
  {nxt : ∀ s x (d : D s x), B s x d → S} {nxt' : ∀ s x (d : D' s x), B' s x d → S'}
  {ρA : ∀ s₁ s₂, A s₁ → A s₂ → Prop} {ρA' ρA'' : ∀ s₁ s₂, A' s₁ → A' s₂ → Prop}
  {ρB : ∀ s₁ (x₁ : A s₁) (d₁ : D s₁ x₁) s₂ (x₂ : A s₂) (d₂ : D s₂ x₂), B s₁ x₁ d₁ → B s₂ x₂ d₂ → Prop}
  {ρB' ρB'' : ∀ s₁ (x₁ : A' s₁) (d₁ : D' s₁ x₁) s₂ (x₂ : A' s₂) (d₂ : D' s₂ x₂),
    B' s₁ x₁ d₁ → B' s₂ x₂ d₂ → Prop}
  {s₀ : S} {s₀' : S'} {eS : Prop} {eA : S → S' → Prop}
  {eB : ∀ s (x : A s) (_ : D s x) s' (x' : A' s') (_ : D' s' x'), Prop}

/-- The clauses of the equality of two codes of trees, after a change of the relations of restriction of the second
code to relations that agree with them on the elements. -/
theorem Code.IWEq.congr_right (h : IWEq sc sc' D D' a a' b b' E E' nxt nxt' ρA ρA' ρB ρB' s₀ s₀' eS eA eB)
    (hA : ∀ s₁ s₂ x₁ x₂, D' s₁ x₁ → D' s₂ x₂ → (ρA' s₁ s₂ x₁ x₂ ↔ ρA'' s₁ s₂ x₁ x₂))
    (hB : ∀ s₁ x₁ d₁ s₂ x₂ d₂ y₁ y₂, E' s₁ x₁ d₁ y₁ → E' s₂ x₂ d₂ y₂ →
      (ρB' s₁ x₁ d₁ s₂ x₂ d₂ y₁ y₂ ↔ ρB'' s₁ x₁ d₁ s₂ x₂ d₂ y₁ y₂)) :
    IWEq sc sc' D D' a a' b b' E E' nxt nxt' ρA ρA'' ρB ρB'' s₀ s₀' eS eA eB where
  eS := h.eS
  dA := h.dA
  dB := h.dB
  dA' := h.dA'
  dB' := h.dB'
  eA := h.eA
  eB := h.eB
  tS := h.tS
  tS' := h.tS'
  tA := h.tA
  tA' := h.tA'
  tB := h.tB
  tB' := h.tB'
  nx := h.nx
  rA := fun s₁ s₂ s₁' s₂' x₁ x₂ x₁' x₂' k₁ k₂ k₁' k₂' r₁ r₂ d₁ d₂ d₁' d₂' rx₁ rx₂ =>
    Iff.trans (h.rA s₁ s₂ s₁' s₂' x₁ x₂ x₁' x₂' k₁ k₂ k₁' k₂' r₁ r₂ d₁ d₂ d₁' d₂' rx₁ rx₂)
      (hA s₁' s₂' x₁' x₂' d₁' d₂')
  rB := fun s₁ s₂ s₁' s₂' x₁ x₂ x₁' x₂' d₁ d₂ d₁' d₂' y₁ y₂ y₁' y₂' k₁ k₂ k₁' k₂' r₁ r₂ rx₁ rx₂ e₁ e₂ e₁' e₂'
      ry₁ ry₂ =>
    Iff.trans (h.rB s₁ s₂ s₁' s₂' x₁ x₂ x₁' x₂' d₁ d₂ d₁' d₂' y₁ y₂ y₁' y₂' k₁ k₂ k₁' k₂' r₁ r₂ rx₁ rx₂ e₁ e₂
      e₁' e₂' ry₁ ry₂) (hB s₁' x₁' d₁' s₂' x₂' d₂' y₁' y₂' e₁' e₂')
  ix := h.ix

end Congr

/-! ## The code of the W-type along the inclusion in a mapping cylinder -/

section SubW

variable {K₀ : BasePreorder.{u}} {Δ Γ : Ctx (BasePreorder.lift K₀)}

/-- Substitution in the index of the child at a position. -/
noncomputable abbrev Tm.subSrc {i : Tm Γ (Ty.U Γ)} {a : Tm (ext Γ (ElCode i)) (Ty.U (ext Γ (ElCode i)))}
    {b : Tm (ext (ext Γ (ElCode i)) (ElCode a)) (Ty.U (ext (ext Γ (ElCode i)) (ElCode a)))}
    (src : Tm (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b))
      ((ElCode i).sub ((wk (ElCode i)).comp ((wk (ElCode a)).comp (wk (ElCode b))))))
    (σ : Hom Δ Γ) :
    Tm (ext (ext (ext Δ (ElCode (i.subU σ))) (ElCode (a.subU (liftEl σ i))))
        (ElCode (b.subU (liftEl (liftEl σ i) a))))
      ((ElCode (i.subU σ)).sub ((wk (ElCode (i.subU σ))).comp ((wk (ElCode (a.subU (liftEl σ i)))).comp
        (wk (ElCode (b.subU (liftEl (liftEl σ i) a))))))) :=
  src.sub (liftEl (liftEl (liftEl σ i) a) b)

end SubW

section Coarse

variable {K₀ : BasePreorder.{u}} {Δ Γ : Ctx (BasePreorder.lift K₀)} (σ : Hom Δ Γ)
  (i : Tm (cyl σ) (Ty.U (cyl σ))) (a : Tm (ext (cyl σ) (ElCode i)) (Ty.U (ext (cyl σ) (ElCode i))))
  (b : Tm (ext (ext (cyl σ) (ElCode i)) (ElCode a)) (Ty.U (ext (ext (cyl σ) (ElCode i)) (ElCode a))))
  (src : Tm (ext (ext (ext (cyl σ) (ElCode i)) (ElCode a)) (ElCode b))
    ((ElCode i).sub ((wk (ElCode i)).comp ((wk (ElCode a)).comp (wk (ElCode b))))))

local notation "iΔ" => Tm.subU i (cylIn σ)
local notation "aΔ" => Tm.subU a (liftEl (cylIn σ) i)
local notation "bΔ" => Tm.subU b (liftEl (liftEl (cylIn σ) i) a)
local notation "srcΔ" => Tm.subSrc src (cylIn σ)

variable {q q' : (BasePreorder.lift K₀).P} {γ : Δ.V q} {γ' : Δ.V q'}

/-- A restriction of an index over `Δ` is one over the cylinder. -/
theorem idxRst_coarse {s : WIdx iΔ γ} {s' : WIdx iΔ γ'} (k : idxRst iΔ s s') :
    idxRst i (γ := Sum.inl γ) (γ' := Sum.inl γ') s s' := by
  obtain ⟨h, r, hx⟩ := k
  exact ⟨h, σ.rel r, hx⟩

/-- Conversely, at two points of `Δ` of which the second is a restriction of the first. -/
theorem idxRst_fine {h₀ : (BasePreorder.lift K₀).le q' q} (e : Δ.R h₀ γ γ') {s : WIdx iΔ γ} {s' : WIdx iΔ γ'}
    (k : idxRst i (γ := Sum.inl γ) (γ' := Sum.inl γ') s s') : idxRst iΔ s s' := by
  obtain ⟨h, r, hx⟩ := k
  exact ⟨h, Ctx.R_factor Δ h (Δ.res_R (upLe s.1) γ) (Δ.R_trans e (Δ.res_R (upLe s'.1) γ')), hx⟩

theorem shRst_coarse {s : WIdx iΔ γ} {s' : WIdx iΔ γ'} {x : WSh iΔ aΔ s} {x' : WSh iΔ aΔ s'}
    (k : shRst iΔ aΔ s s' x x') : shRst i a (γ := Sum.inl γ) (γ' := Sum.inl γ') s s' x x' := by
  obtain ⟨d, d', h, ⟨r, hx⟩, hy⟩ := k
  exact ⟨d, d', h, ⟨σ.rel r, hx⟩, hy⟩

theorem shRst_fine {h₀ : (BasePreorder.lift K₀).le q' q} (e : Δ.R h₀ γ γ') {s : WIdx iΔ γ} {s' : WIdx iΔ γ'}
    {x : WSh iΔ aΔ s} {x' : WSh iΔ aΔ s'} (k : shRst i a (γ := Sum.inl γ) (γ' := Sum.inl γ') s s' x x') :
    shRst iΔ aΔ s s' x x' := by
  obtain ⟨d, d', h, ⟨r, hx⟩, hy⟩ := k
  exact ⟨d, d', h, ⟨Ctx.R_factor Δ h (Δ.res_R (upLe s.1) γ) (Δ.R_trans e (Δ.res_R (upLe s'.1) γ')), hx⟩, hy⟩

theorem posRst_coarse {s : WIdx iΔ γ} {s' : WIdx iΔ γ'} {x : WSh iΔ aΔ s} {x' : WSh iΔ aΔ s'}
    {d : shD iΔ aΔ s x} {d' : shD iΔ aΔ s' x'} {y : WPos iΔ aΔ bΔ s x d} {y' : WPos iΔ aΔ bΔ s' x' d'}
    (k : posRst iΔ aΔ bΔ s x d s' x' d' y y') :
    posRst i a b (γ := Sum.inl γ) (γ' := Sum.inl γ') s x d s' x' d' y y' := by
  obtain ⟨h, ⟨⟨r, hx⟩, hy⟩, hz⟩ := k
  exact ⟨h, ⟨⟨σ.rel r, hx⟩, hy⟩, hz⟩

theorem posRst_fine {h₀ : (BasePreorder.lift K₀).le q' q} (e : Δ.R h₀ γ γ') {s : WIdx iΔ γ} {s' : WIdx iΔ γ'}
    {x : WSh iΔ aΔ s} {x' : WSh iΔ aΔ s'} {d : shD iΔ aΔ s x} {d' : shD iΔ aΔ s' x'}
    {y : WPos iΔ aΔ bΔ s x d} {y' : WPos iΔ aΔ bΔ s' x' d'}
    (k : posRst i a b (γ := Sum.inl γ) (γ' := Sum.inl γ') s x d s' x' d' y y') :
    posRst iΔ aΔ bΔ s x d s' x' d' y y' := by
  obtain ⟨h, ⟨⟨r, hx⟩, hy⟩, hz⟩ := k
  exact ⟨h, ⟨⟨Ctx.R_factor Δ h
      (Δ.R_trans (Δ.res_R (upLe s.1) γ) (Δ.res_R (upLe y.1) (Δ.at γ s.1)))
      (Δ.R_trans (Δ.R_trans e (Δ.res_R (upLe s'.1) γ')) (Δ.res_R (upLe y'.1) (Δ.at γ' s'.1))), hx⟩, hy⟩, hz⟩

/-- The code of the trees over `Δ` equals the code over the cylinder at the same point and index. -/
theorem wCodeAt_cylIn_eq {s₀ : WIdx iΔ γ} (hs : idxRel iΔ s₀ s₀) :
    (wCodeAt iΔ aΔ bΔ srcΔ γ s₀).eq (wCodeAt i a b src (Sum.inl γ : (cyl σ).V q) s₀) :=
  Code.IWEq.congr_right (ρA'' := shRst i a (γ := (Sum.inl γ : (cyl σ).V q)) (γ' := (Sum.inl γ : (cyl σ).V q)))
    (ρB'' := posRst i a b (γ := (Sum.inl γ : (cyl σ).V q)) (γ' := (Sum.inl γ : (cyl σ).V q)))
    (wCodeAt_eq iΔ aΔ bΔ srcΔ (Δ.R_refl q γ) hs)
    (fun _ _ _ _ _ _ => ⟨shRst_coarse σ i a, shRst_fine σ i a (Δ.R_refl q γ)⟩)
    (fun _ _ _ _ _ _ _ _ _ _ => ⟨posRst_coarse σ i a b, posRst_fine σ i a b (Δ.R_refl q γ)⟩)

/-- A tree is natural for the relations of restriction over `Δ` exactly when it is for those over the cylinder. -/
theorem nat_cylIn_iff {s : WIdx iΔ γ} (T : WCar iΔ aΔ bΔ srcΔ γ s) :
    IWRel (fun _ _ => True) (shRst i a (γ := (Sum.inl γ : (cyl σ).V q)) (γ' := (Sum.inl γ : (cyl σ).V q)))
        (posRst i a b (γ := (Sum.inl γ : (cyl σ).V q)) (γ' := (Sum.inl γ : (cyl σ).V q))) T T ↔
      IWRel (fun _ _ => True) (shRst iΔ aΔ (γ := γ) (γ' := γ)) (posRst iΔ aΔ bΔ (γ := γ) (γ' := γ)) T T :=
  ⟨IWRel.mono (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ k => shRst_fine σ i a (Δ.R_refl q γ) k)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ k => posRst_coarse σ i a b k),
    IWRel.mono (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ k => shRst_coarse σ i a k)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ k => posRst_fine σ i a b (Δ.R_refl q γ) k)⟩

/-- The relation of a code over `Δ` and a code over the cylinder is the relation of the two codes over `Δ`. -/
theorem wCodeAt_cylIn_rel {γ₁ γ₂ : Δ.V q} {s₁ : WIdx iΔ γ₁} {s₂ : WIdx iΔ γ₂} (T₁ : WCar iΔ aΔ bΔ srcΔ γ₁ s₁)
    (T₂ : WCar iΔ aΔ bΔ srcΔ γ₂ s₂) :
    (wCodeAt iΔ aΔ bΔ srcΔ γ₁ s₁).rel (wCodeAt i a b src (Sum.inl γ₂ : (cyl σ).V q) s₂) T₁ T₂ ↔
      (wCodeAt iΔ aΔ bΔ srcΔ γ₁ s₁).rel (wCodeAt iΔ aΔ bΔ srcΔ γ₂ s₂) T₁ T₂ :=
  ⟨fun H => ⟨H.1, H.2.1, (nat_cylIn_iff σ i a b src T₂).mp H.2.2⟩,
    fun H => ⟨H.1, H.2.1, (nat_cylIn_iff σ i a b src T₂).mpr H.2.2⟩⟩

/-- A restriction of a tree over `Δ` restricts to the restriction of the tree by the restriction function of the code
over the cylinder. -/
theorem WRst.res_cylIn {h₀ : (BasePreorder.lift K₀).le q' q} (e : Δ.R h₀ γ γ') {s₀ s : WIdx iΔ γ}
    {s' : WIdx iΔ γ'} (k : idxRst i (γ := Sum.inl γ) (γ' := Sum.inl γ') s s') {T₀ : WCar iΔ aΔ bΔ srcΔ γ s₀}
    {T : WCar iΔ aΔ bΔ srcΔ γ s} (h : WRst iΔ aΔ bΔ srcΔ T₀ T) :
    WRst iΔ aΔ bΔ srcΔ T₀ (wRes i a b src (γ := Sum.inl γ) (γ' := Sum.inl γ') k T) :=
  IWRel.map_right (rs₀ := idxRst iΔ) (ra₀ := shRst iΔ aΔ) (rb₀ := posRst iΔ aΔ bΔ) (rs₁ := idxRst iΔ)
    (ra := shRst iΔ aΔ) (rb := posRst iΔ aΔ bΔ)
    (fun _ _ _ k₀ k => idxRst.trans iΔ k₀ (idxRst_fine σ i e k))
    (fun _ _ _ k _ x d _ kx => shRst.trans iΔ aΔ kx (shRst_fine σ i a e
      ⟨d, a.rawRes_dom (idxRst.edge i k) d, idxRst.le i k, resShEdge i a k x d⟩))
    (fun _ _ _ k _ _ x d _ _ _ _ _ _ ky => posRst_fine σ i a b (Δ.R_refl q γ)
      (posRst.back i a b (resShEdge i a k x d) (posRst_coarse σ i a b ky)))
    T T₀ k h

/-- The code of the W-type over `Δ`, for the data restricted from the cylinder, is the code over the cylinder at the
points of `Δ`. -/
theorem codeW_cylIn (p : (BasePreorder.lift K₀).P) (δ : (ext Δ (ElCode iΔ)).V p) :
    CodePresheaf.Rel ((BasePreorder.lift K₀).refl p) ((Tm.codeW iΔ aΔ bΔ srcΔ).V p δ)
      ((Tm.codeW i a b src).V p ((liftEl (cylIn σ) i).map p δ)) := by
  refine ⟨fun s h' => wCodeAt_cylIn_eq σ i a b src (wRoot_dom iΔ _), ?_⟩
  intro s t h' h'' x y H
  have H' := (wCodeAt_cylIn_rel σ i a b src x y).mp H
  obtain ⟨H₀, n₁, n₂⟩ := WRst_of_rel iΔ aΔ bΔ srcΔ (Δ.R_refl _ _) H'
  refine (wCodeAt_cylIn_rel σ i a b src _ _).mpr ?_
  exact rel_of_common iΔ aΔ bΔ srcΔ (Δ.R_refl _ _) (wRoot_dom iΔ _)
    (WRst.res iΔ aΔ bΔ srcΔ (wRoot_rst iΔ (resEdge h' h'' δ)) n₁)
    (WRst.trans iΔ aΔ bΔ srcΔ H₀ (WRst.res_cylIn σ i a b src (resEdge h' h'' δ).fst
      (wRoot_rst i (resEdge h' h'' ((liftEl (cylIn σ) i).map p δ))) n₂))

end Coarse

/-! ## Stability of the code of the W-type -/

section Stability

variable {K₀ : BasePreorder.{u}} {Δ Γ : Ctx (BasePreorder.lift K₀)}
  (i : Tm Γ (Ty.U Γ)) (a : Tm (ext Γ (ElCode i)) (Ty.U (ext Γ (ElCode i))))
  (b : Tm (ext (ext Γ (ElCode i)) (ElCode a)) (Ty.U (ext (ext Γ (ElCode i)) (ElCode a))))
  (src : Tm (ext (ext (ext Γ (ElCode i)) (ElCode a)) (ElCode b))
    ((ElCode i).sub ((wk (ElCode i)).comp ((wk (ElCode a)).comp (wk (ElCode b))))))
  (σ : Hom Δ Γ)

/-- **The code of the indexed W-type is stable under substitution**, as an equality of the universe. -/
theorem codeW_sub (p : (BasePreorder.lift K₀).P) (δ : (ext Δ (ElCode (i.subU σ))).V p) :
    CodePresheaf.Rel ((BasePreorder.lift K₀).refl p)
      ((Tm.codeW (i.subU σ) (a.subU (liftEl σ i)) (b.subU (liftEl (liftEl σ i) a)) (Tm.subSrc src σ)).V p δ)
      ((Tm.codeW i a b src).V p ((liftEl σ i).map p δ)) :=
  CodePresheaf.Rel_trans (h := (BasePreorder.lift K₀).refl p) (h' := (BasePreorder.lift K₀).refl p)
    (codeW_cylIn σ (i.subU (cylOut σ)) (a.subU (liftEl (cylOut σ) i))
      (b.subU (liftEl (liftEl (cylOut σ) i) a)) (Tm.subSrc src (cylOut σ)) p δ)
    ((Tm.codeW (i.subU (cylOut σ)) (a.subU (liftEl (cylOut σ) i))
      (b.subU (liftEl (liftEl (cylOut σ) i) a)) (Tm.subSrc src (cylOut σ))).R
      (h := (BasePreorder.lift K₀).refl p) (γ := ⟨Sum.inl δ.1, δ.2⟩) (γ' := ⟨Sum.inr (σ.map p δ.1), δ.2⟩)
      ⟨cyl_edge σ p δ.1, (ElCode i).R_refl p (σ.map p δ.1) δ.2⟩)

/-- The substituted data are the substitutions `Tm.sub` along the liftings of `σ`: their types agree by `rfl`. -/
example : (i.subU σ : Tm Δ ((Ty.U Γ).sub σ)) = i.sub σ := rfl

example : (a.subU (liftEl σ i) : Tm (ext Δ ((ElCode i).sub σ)) ((Ty.U (ext Γ (ElCode i))).sub (lift σ (ElCode i)))) =
    a.sub (lift σ (ElCode i)) := rfl

example : (b.subU (liftEl (liftEl σ i) a) : Tm (ext (ext Δ ((ElCode i).sub σ)) ((ElCode a).sub (lift σ (ElCode i))))
      ((Ty.U (ext (ext Γ (ElCode i)) (ElCode a))).sub (lift (lift σ (ElCode i)) (ElCode a)))) =
    b.sub (lift (lift σ (ElCode i)) (ElCode a)) := rfl

example : (Tm.subSrc src σ : Tm
      (ext (ext (ext Δ ((ElCode i).sub σ)) ((ElCode a).sub (lift σ (ElCode i))))
        ((ElCode b).sub (lift (lift σ (ElCode i)) (ElCode a))))
      (((ElCode i).sub ((wk (ElCode i)).comp ((wk (ElCode a)).comp (wk (ElCode b))))).sub
        (lift (lift (lift σ (ElCode i)) (ElCode a)) (ElCode b)))) =
    src.sub (lift (lift (lift σ (ElCode i)) (ElCode a)) (ElCode b)) := rfl

/-- The same statement for the substitutions `Tm.sub`, as the relation of the universe along the reflexive edge. -/
theorem codeW_sub_R (p : (BasePreorder.lift K₀).P) (δ : (ext Δ (ElCode (i.sub σ))).V p) :
    (Ty.U (ext Δ (ElCode (i.sub σ)))).R ((ext Δ (ElCode (i.sub σ))).R_refl p δ)
      ((Tm.codeW (i.sub σ) (a.sub (lift σ (ElCode i))) (b.sub (lift (lift σ (ElCode i)) (ElCode a)))
        (src.sub (lift (lift (lift σ (ElCode i)) (ElCode a)) (ElCode b)))).V p δ)
      ((Tm.codeW i a b src).V p ((lift σ (ElCode i)).map p δ)) :=
  codeW_sub i a b src σ p δ

/-- The codes of the trees over `Δ`, for the substituted data, and over `Γ` are equal, at a point of `Δ` and a point of
`Γ` related to its image and at related indices. -/
theorem wCodeAt_sub_eq {q : (BasePreorder.lift K₀).P} {d : Δ.V q} {g : Γ.V q}
    (e : Γ.R ((BasePreorder.lift K₀).refl q) (σ.map q d) g) {s₁ : WIdx (i.subU σ) d} {s₂ : WIdx i g}
    (hs : (idxCode (i.subU σ) d).rel (idxCode i g) s₁ s₂) :
    (wCodeAt (i.subU σ) (a.subU (liftEl σ i)) (b.subU (liftEl (liftEl σ i) a)) (Tm.subSrc src σ) d s₁).eq
      (wCodeAt i a b src g s₂) :=
  eq_trans
    (wCodeAt_cylIn_eq σ (i.subU (cylOut σ)) (a.subU (liftEl (cylOut σ) i))
      (b.subU (liftEl (liftEl (cylOut σ) i) a)) (Tm.subSrc src (cylOut σ)) (γ := d) (s₀ := s₁)
      (rel_left (idxCode_eq (i.subU (cylOut σ)) (γ₁ := Sum.inl d) (γ₂ := Sum.inr g) e) hs))
    (wCodeAt_eq (i.subU (cylOut σ)) (a.subU (liftEl (cylOut σ) i))
      (b.subU (liftEl (liftEl (cylOut σ) i) a)) (Tm.subSrc src (cylOut σ)) (γ₁ := Sum.inl d) (γ₂ := Sum.inr g) e hs)

/-- For the identity substitution this is the equality of the codes at two related points of one context. -/
example {q : (BasePreorder.lift K₀).P} {γ₁ γ₂ : Γ.V q} (e : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₂)
    {s₁ : WIdx i γ₁} {s₂ : WIdx i γ₂} (hs : idxRel i s₁ s₂) :
    (wCodeAt i a b src γ₁ s₁).eq (wCodeAt i a b src γ₂ s₂) :=
  wCodeAt_sub_eq i a b src (Hom.id Γ) e hs

end Stability

end Sheaf
