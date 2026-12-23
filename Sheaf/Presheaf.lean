/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Setoid

/-!
# Presheaves of setoids on a preorder

A context over a preorder `K` (`Ctx K`) is a presheaf of setoids given by its restriction *relation*: a type `V p` for each
stage `p`, and for `q ≤ p` a relation `R h x y`, read "`y` is a restriction of `x`". It is reflexive and symmetric along
identities, transitive along composites, total (`res`, `res_R`) and functional up to the equality of the setoid (`R_func`).
The relation along the identity of `p` is the equality of the setoid at `p`. A type over `Γ` (`Ty Γ`) is a presheaf of
setoids on the category of elements of `Γ`, in the same form.

With restriction *functions*, substitution in a type transports along the naturality of the substitution, and the laws of
substitution hold only up to the functor laws. With relations substitution pulls the relations back, and the laws of
substitution hold by `rfl`. This presentation is that of P.-M. Pédrot, *Russian Constructivism in a Prefascist Theory*, 2020.

An element of the dependent product `Ty.pi` at a stage is a function on all later stages, natural along the restriction
relation (`Ty.PiNat`); it is restricted by precomposition (`Ty.piRes`).

* `BasePreorder`, `Ctx`, `Hom`, `Ty`, `Tm`, `Ty.sub`, `Tm.sub`, `unit`, `ext`, `wk`, `var`, `extend`: the category with
  families. `yo p` is the presheaf represented by the stage `p`.
* `Ty.sub_id`, `Ty.sub_comp`, `wk_extend`, `var_sub_extend`, `extend_comp`: its laws, by `rfl`.
* `Ty.sigma`, `Ty.pi`, `Ty.id`, `Ty.nat`: the type formers. Dependent sums and identity types are stable under substitution
  by `rfl` (`Ty.sigma_sub`, `Ty.id_sub`). For products `β` holds by `rfl` (`Tm.app_lam`), and `η` is an identity of the
  model (`Tm.lam_app_id`).
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid)

/-! ## The base category -/

/-- A preorder in `Type u`: `le q p` reads `q ≤ p`, the stage `q` is later than `p`; restriction
goes from `p` to `q`. -/
structure BasePreorder : Type (u + 1) where
  /-- The stages. -/
  P : Type u
  /-- The order: `le q p` is `q ≤ p`. -/
  le : P → P → Prop
  /-- Reflexivity. -/
  refl : ∀ p, le p p
  /-- Transitivity: `r ≤ q` and `q ≤ p` give `r ≤ p`. -/
  trans : ∀ {p q r}, le r q → le q p → le r p

variable {K : BasePreorder.{u}}

/-! ## Contexts, substitutions, types, terms -/

/-- A context: a setoid presheaf over `K` given by its restriction relation. -/
structure Ctx (K : BasePreorder.{u}) : Type (u + 1) where
  /-- The elements at a stage. -/
  V : K.P → Type u
  /-- `R h x y`: `y` is a restriction of `x` along `h : q ≤ p`. -/
  R : ∀ {p q}, K.le q p → V p → V q → Prop
  /-- Reflexivity along the identity. -/
  R_refl : ∀ p x, R (K.refl p) x x
  /-- Symmetry along the identity. -/
  R_symm : ∀ {p x y}, R (K.refl p) x y → R (K.refl p) y x
  /-- Transitivity along composites. -/
  R_trans : ∀ {p q s} {h : K.le q p} {h' : K.le s q} {x y z},
    R h x y → R h' y z → R (K.trans h' h) x z
  /-- The chosen restriction. -/
  res : ∀ {p q}, K.le q p → V p → V q
  /-- The chosen restriction is a restriction. -/
  res_R : ∀ {p q} (h : K.le q p) x, R h x (res h x)
  /-- Restrictions are unique up to the setoid equality. -/
  R_func : ∀ {p q} {h : K.le q p} {x y y'}, R h x y → R h x y' → R (K.refl q) y y'

/-- A substitution: a family of maps that preserves the restriction relations. -/
structure Hom (Δ Γ : Ctx K) : Type u where
  /-- The map at each stage. -/
  map : ∀ p, Δ.V p → Γ.V p
  /-- Restrictions go to restrictions. -/
  rel : ∀ {p q} {h : K.le q p} {x y}, Δ.R h x y → Γ.R h (map p x) (map q y)

section Category

variable {Γ Δ Θ Ξ : Ctx K}

/-- The identity substitution. -/
def Hom.id (Γ : Ctx K) : Hom Γ Γ where
  map := fun _ x => x
  rel := fun e => e

/-- Composition of substitutions, `σ` after `τ`. -/
def Hom.comp (σ : Hom Δ Γ) (τ : Hom Θ Δ) : Hom Θ Γ where
  map := fun p x => σ.map p (τ.map p x)
  rel := fun e => σ.rel (τ.rel e)

end Category

/-- A type over `Γ`: a setoid presheaf over the category of elements of `Γ`, given by its
restriction relation over each edge `r : Γ.R h γ γ'`. -/
structure Ty (Γ : Ctx K) : Type (u + 1) where
  /-- The elements over `γ` at stage `p`. -/
  V : ∀ p, Γ.V p → Type u
  /-- The restriction relation over an edge of the category of elements. -/
  R : ∀ {p q} {h : K.le q p} {γ γ'}, Γ.R h γ γ' → V p γ → V q γ' → Prop
  /-- Reflexivity along the identity edge. -/
  R_refl : ∀ p γ a, R (Γ.R_refl p γ) a a
  /-- Symmetry along edges over the identity arrow. -/
  R_symm : ∀ {p γ γ'} {r : Γ.R (K.refl p) γ γ'} {a a'}, R r a a' → R (Γ.R_symm r) a' a
  /-- Transitivity along composites. -/
  R_trans : ∀ {p q s} {h : K.le q p} {h' : K.le s q} {γ₁ γ₂ γ₃} {r₁ : Γ.R h γ₁ γ₂}
    {r₂ : Γ.R h' γ₂ γ₃} {a b c}, R r₁ a b → R r₂ b c → R (Γ.R_trans r₁ r₂) a c
  /-- The chosen restriction along an edge. -/
  res : ∀ {p q} {h : K.le q p} {γ γ'}, Γ.R h γ γ' → V p γ → V q γ'
  /-- The chosen restriction is a restriction. -/
  res_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') a, R r a (res r a)
  /-- Restrictions are unique up to the setoid equality. -/
  R_func : ∀ {p q} {h : K.le q p} {γ γ₁ γ₂} {r₁ : Γ.R h γ γ₁} {r₂ : Γ.R h γ γ₂} {a b b'},
    R r₁ a b → R r₂ a b' → R (Γ.R_func r₁ r₂) b b'

/-- A term: a section that preserves the restriction relations. -/
structure Tm (Γ : Ctx K) (A : Ty Γ) : Type u where
  /-- The value at a stage and an element of the context. -/
  V : ∀ p γ, A.V p γ
  /-- Values at related elements are related. -/
  R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ'), A.R r (V p γ) (V q γ')

section Basic

variable {Γ Δ Θ : Ctx K}

/-- Substitution in a type: the relations are pulled back. -/
def Ty.sub (A : Ty Γ) (σ : Hom Δ Γ) : Ty Δ where
  V := fun p δ => A.V p (σ.map p δ)
  R := fun r => A.R (σ.rel r)
  R_refl := fun p δ a => A.R_refl p (σ.map p δ) a
  R_symm := fun h => A.R_symm h
  R_trans := fun h h' => A.R_trans h h'
  res := fun r => A.res (σ.rel r)
  res_R := fun r => A.res_R (σ.rel r)
  R_func := fun h h' => A.R_func h h'

/-- Substitution in a term. -/
def Tm.sub {A : Ty Γ} (a : Tm Γ A) (σ : Hom Δ Γ) : Tm Δ (A.sub σ) where
  V := fun p δ => a.V p (σ.map p δ)
  R := fun r => a.R (σ.rel r)

theorem Ty.sub_id (A : Ty Γ) : A.sub (Hom.id Γ) = A := rfl

theorem Ty.sub_comp (A : Ty Γ) (τ : Hom Δ Γ) (σ : Hom Θ Δ) :
    (A.sub τ).sub σ = A.sub (τ.comp σ) := rfl

theorem Tm.sub_id {A : Ty Γ} (a : Tm Γ A) : (a.sub (Hom.id Γ) : Tm Γ A) = a := rfl

theorem Tm.sub_comp {A : Ty Γ} (a : Tm Γ A) (τ : Hom Δ Γ) (σ : Hom Θ Δ) :
    ((a.sub τ).sub σ : Tm Θ ((A.sub τ).sub σ)) = a.sub (τ.comp σ) := rfl

end Basic

/-! ## The substitution calculus -/

section Calculus

variable {Γ Δ Θ : Ctx K} {A : Ty Γ}

/-- The terminal context. -/
def unit (K : BasePreorder.{u}) : Ctx K where
  V := fun _ => PUnit
  R := fun _ _ _ => True
  R_refl := fun _ _ => trivial
  R_symm := fun _ => trivial
  R_trans := fun _ _ => trivial
  res := fun _ _ => ⟨⟩
  res_R := fun _ _ => trivial
  R_func := fun _ _ => trivial

/-- The substitution into the terminal context. -/
def toUnit (Γ : Ctx K) : Hom Γ (unit K) where
  map := fun _ _ => ⟨⟩
  rel := fun _ => trivial

/-- The representable presheaf of a stage `p`: the stages below `p`, with the Yoneda
restriction. -/
def yo (p : K.P) : Ctx K where
  V := fun q => Proof.{u} (K.le q p)
  R := fun _ _ _ => True
  R_refl := fun _ _ => trivial
  R_symm := fun _ => trivial
  R_trans := fun _ _ => trivial
  res := fun h x => ⟨⟨K.trans h x.down.down⟩⟩
  res_R := fun _ _ => trivial
  R_func := fun _ _ => trivial

/-- Context extension: pairs, related when both components are. -/
def ext (Γ : Ctx K) (A : Ty Γ) : Ctx K where
  V := fun p => Σ γ, A.V p γ
  R := fun h x y => ∃ r : Γ.R h x.1 y.1, A.R r x.2 y.2
  R_refl := fun p x => ⟨Γ.R_refl p x.1, A.R_refl p x.1 x.2⟩
  R_symm := fun e => ⟨Γ.R_symm e.fst, A.R_symm e.snd⟩
  R_trans := fun e e' => ⟨Γ.R_trans e.fst e'.fst, A.R_trans e.snd e'.snd⟩
  res := fun h x => ⟨Γ.res h x.1, A.res (Γ.res_R h x.1) x.2⟩
  res_R := fun h x => ⟨Γ.res_R h x.1, A.res_R (Γ.res_R h x.1) x.2⟩
  R_func := fun e e' => ⟨Γ.R_func e.fst e'.fst, A.R_func e.snd e'.snd⟩

/-- The edge of a context extension given by an edge of `Γ` and a relatedness proof. -/
abbrev edge {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} {a : A.V p γ} {a' : A.V q γ'}
    (r : Γ.R h γ γ') (s : A.R r a a') : (ext Γ A).R h ⟨γ, a⟩ ⟨γ', a'⟩ :=
  ⟨r, s⟩

/-- The weakening substitution. -/
def wk (A : Ty Γ) : Hom (ext Γ A) Γ where
  map := fun _ x => x.1
  rel := fun e => e.fst

/-- The variable. -/
def var (A : Ty Γ) : Tm (ext Γ A) (A.sub (wk A)) where
  V := fun _ x => x.2
  R := fun e => e.snd

/-- The substitution into a context extension given by a substitution and a term. -/
def extend (σ : Hom Δ Γ) (a : Tm Δ (A.sub σ)) : Hom Δ (ext Γ A) where
  map := fun p δ => ⟨σ.map p δ, a.V p δ⟩
  rel := fun e => ⟨σ.rel e, a.R e⟩

/-- Instantiation of the last variable by a term. -/
abbrev inst (a : Tm Γ A) : Hom Γ (ext Γ A) := extend (Hom.id Γ) a

/-- The lifting of a substitution to a context extension. -/
abbrev lift (σ : Hom Δ Γ) (A : Ty Γ) : Hom (ext Δ (A.sub σ)) (ext Γ A) :=
  extend (σ.comp (wk (A.sub σ))) (var (A.sub σ))

theorem wk_extend (σ : Hom Δ Γ) (a : Tm Δ (A.sub σ)) : (wk A).comp (extend σ a) = σ := rfl

theorem var_sub_extend (σ : Hom Δ Γ) (a : Tm Δ (A.sub σ)) :
    ((var A).sub (extend σ a) : Tm Δ (A.sub σ)) = a := rfl

theorem extend_wk_var (A : Ty Γ) : extend (wk A) (var A) = Hom.id (ext Γ A) := rfl

theorem extend_comp (σ : Hom Δ Γ) (a : Tm Δ (A.sub σ)) (τ : Hom Θ Δ) :
    (extend σ a).comp τ = extend (σ.comp τ) (a.sub τ) := rfl

end Calculus

/-! ## Dependent sums -/

section Sigma

variable {Γ Δ : Ctx K} {A : Ty Γ} {B : Ty (ext Γ A)}

/-- The dependent sum: pairs, related componentwise. -/
def Ty.sigma (A : Ty Γ) (B : Ty (ext Γ A)) : Ty Γ where
  V := fun p γ => Σ a : A.V p γ, B.V p ⟨γ, a⟩
  R := fun r x y => ∃ s : A.R r x.1 y.1, B.R (edge r s) x.2 y.2
  R_refl := fun p γ x => ⟨A.R_refl p γ x.1, B.R_refl p ⟨γ, x.1⟩ x.2⟩
  R_symm := fun e => ⟨A.R_symm e.fst, B.R_symm e.snd⟩
  R_trans := fun e e' => ⟨A.R_trans e.fst e'.fst, B.R_trans e.snd e'.snd⟩
  res := fun r x => ⟨A.res r x.1, B.res (edge r (A.res_R r x.1)) x.2⟩
  res_R := fun r x => ⟨A.res_R r x.1, B.res_R (edge r (A.res_R r x.1)) x.2⟩
  R_func := fun e e' => ⟨A.R_func e.fst e'.fst, B.R_func e.snd e'.snd⟩

theorem Ty.sigma_sub (A : Ty Γ) (B : Ty (ext Γ A)) (σ : Hom Δ Γ) :
    (Ty.sigma A B).sub σ = Ty.sigma (A.sub σ) (B.sub (lift σ A)) := rfl

/-- Pairing. -/
def Tm.mkPair (a : Tm Γ A) (b : Tm Γ (B.sub (inst a))) : Tm Γ (Ty.sigma A B) where
  V := fun p γ => ⟨a.V p γ, b.V p γ⟩
  R := fun r => ⟨a.R r, b.R r⟩

/-- The first projection. -/
def Tm.fst (t : Tm Γ (Ty.sigma A B)) : Tm Γ A where
  V := fun p γ => (t.V p γ).1
  R := fun r => (t.R r).fst

/-- The second projection. -/
def Tm.snd (t : Tm Γ (Ty.sigma A B)) : Tm Γ (B.sub (inst (Tm.fst t))) where
  V := fun p γ => (t.V p γ).2
  R := fun r => (t.R r).snd

theorem Tm.fst_mkPair (a : Tm Γ A) (b : Tm Γ (B.sub (inst a))) :
    Tm.fst (Tm.mkPair (B := B) a b) = a := rfl

theorem Tm.snd_mkPair (a : Tm Γ A) (b : Tm Γ (B.sub (inst a))) :
    Tm.snd (Tm.mkPair (B := B) a b) = b := rfl

theorem Tm.mkPair_fst_snd (t : Tm Γ (Ty.sigma A B)) : Tm.mkPair (Tm.fst t) (Tm.snd t) = t :=
  rfl

end Sigma

/-! ## Dependent products over all later stages -/

section Pi

variable {Γ Δ : Ctx K} {A : Ty Γ} {B : Ty (ext Γ A)}

/-- A Kripke function at `(p, γ)`: for every later stage `q`, restriction `γ'` of `γ` and
element `a` at `(q, γ')`, a value at `(q, ⟨γ', a⟩)`. -/
abbrev Ty.PiF (A : Ty Γ) (B : Ty (ext Γ A)) (p : K.P) (γ : Γ.V p) : Type u :=
  ∀ q (h : K.le q p) (γ' : Γ.V q), Γ.R h γ γ' → ∀ a : A.V q γ', B.V q ⟨γ', a⟩

/-- Naturality of a Kripke function: related arguments at later stages give related values. -/
abbrev Ty.PiNat (A : Ty Γ) (B : Ty (ext Γ A)) {p : K.P} {γ : Γ.V p} (f : Ty.PiF A B p γ) :
    Prop :=
  ∀ q s (h : K.le q p) (h' : K.le s q) γ' γ'' (r : Γ.R h γ γ') (r' : Γ.R h' γ' γ'')
    (a : A.V q γ') (a' : A.V s γ'') (ra : A.R r' a a'),
    B.R (edge r' ra) (f q h γ' r a) (f s (K.trans h' h) γ'' (Γ.R_trans r r') a')

/-- The elements of the product at `(p, γ)`: natural Kripke functions. -/
abbrev Ty.PiV (A : Ty Γ) (B : Ty (ext Γ A)) (p : K.P) (γ : Γ.V p) : Type u :=
  {f : Ty.PiF A B p γ // Ty.PiNat A B f}

/-- The restriction relation of the product: agreement at every common later stage. -/
abbrev Ty.PiR (A : Ty Γ) (B : Ty (ext Γ A)) {p q : K.P} {h : K.le q p} {γ : Γ.V p}
    {γ' : Γ.V q} (r : Γ.R h γ γ') (f : Ty.PiV A B p γ) (g : Ty.PiV A B q γ') : Prop :=
  ∀ s (h' : K.le s q) γ'' (r' : Γ.R h' γ' γ'') (a : A.V s γ''),
    B.R ((ext Γ A).R_refl s ⟨γ'', a⟩) (f.1 s (K.trans h' h) γ'' (Γ.R_trans r r') a)
      (g.1 s h' γ'' r' a)

/-- The Yoneda-style restriction of a natural Kripke function: precomposition. -/
def Ty.piRes (A : Ty Γ) (B : Ty (ext Γ A)) {p q : K.P} {h : K.le q p} {γ : Γ.V p}
    {γ' : Γ.V q} (r : Γ.R h γ γ') (f : Ty.PiV A B p γ) : Ty.PiV A B q γ' :=
  ⟨fun s h' γ'' r' a => f.1 s (K.trans h' h) γ'' (Γ.R_trans r r') a,
    fun s t h' h'' γ'' γ''' r' r'' a a' ra =>
      f.2 s t (K.trans h' h) h'' γ'' γ''' (Γ.R_trans r r') r'' a a' ra⟩

/-- The dependent product: natural Kripke functions over all later stages. -/
def Ty.pi (A : Ty Γ) (B : Ty (ext Γ A)) : Ty Γ where
  V := Ty.PiV A B
  R := fun r f g => Ty.PiR A B r f g
  R_refl := fun _ _ _ _ _ _ _ _ => B.R_refl _ _ _
  R_symm := fun {_ _ _ r} {_ _} hfg s h' γ'' r' a =>
    B.R_symm (hfg s h' γ'' (Γ.R_trans (Γ.R_symm r) r') a)
  R_trans := fun {_ _ _ _ h₂ _ _ _ _ r₂} {_ _ _} hfg hgk s h' γ'' r' a =>
    B.R_trans (hfg s (K.trans h' h₂) γ'' (Γ.R_trans r₂ r') a) (hgk s h' γ'' r' a)
  res := fun r f => Ty.piRes A B r f
  res_R := fun _ _ _ _ _ _ _ => B.R_refl _ _ _
  R_func := fun {_ _ _ _ _ _ r₁ r₂} {_ _ _} h₁ h₂ s h' γ'' r' a =>
    B.R_trans (B.R_symm (h₁ s h' γ'' (Γ.R_trans (Γ.R_func r₁ r₂) r') a)) (h₂ s h' γ'' r' a)

/-- Abstraction. -/
def Tm.lam (t : Tm (ext Γ A) B) : Tm Γ (Ty.pi A B) where
  V := fun _ _ => ⟨fun q _ γ' _ a => t.V q ⟨γ', a⟩,
    fun _ _ _ _ _ _ _ r' _ _ ra => t.R (edge r' ra)⟩
  R := fun _ _ _ _ _ _ => B.R_refl _ _ _

/-- Application to the last variable. -/
def Tm.app (f : Tm Γ (Ty.pi A B)) : Tm (ext Γ A) B where
  V := fun p x => (f.V p x.1).1 p (K.refl p) x.1 (Γ.R_refl p x.1) x.2
  R := fun {p q h x y} e =>
    B.R_trans
      ((f.V p x.1).2 p q (K.refl p) h x.1 y.1 (Γ.R_refl p x.1) e.fst x.2 y.2 e.snd)
      (f.R e.fst q (K.refl q) y.1 (Γ.R_refl q y.1) y.2)

theorem Tm.app_lam (t : Tm (ext Γ A) B) : Tm.app (Tm.lam t) = t := rfl

end Pi

/-! ## Stability of the product, up to isomorphism -/

section StabilityIso

variable {Γ Δ : Ctx K}

/-- An isomorphism of types of the model: maps in both directions that preserve the restriction
relations and are inverse up to the setoid equality. -/
structure Ty.Iso (X Y : Ty Γ) : Type u where
  /-- The forward map. -/
  to : ∀ p γ, X.V p γ → Y.V p γ
  /-- The backward map. -/
  inv : ∀ p γ, Y.V p γ → X.V p γ
  /-- The forward map preserves the relations. -/
  to_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') {x y}, X.R r x y →
    Y.R r (to p γ x) (to q γ' y)
  /-- The backward map preserves the relations. -/
  inv_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') {x y}, Y.R r x y →
    X.R r (inv p γ x) (inv q γ' y)
  /-- Left inverse up to the setoid equality. -/
  inv_to : ∀ p γ x, X.R (Γ.R_refl p γ) (inv p γ (to p γ x)) x
  /-- Right inverse up to the setoid equality. -/
  to_inv : ∀ p γ y, Y.R (Γ.R_refl p γ) (to p γ (inv p γ y)) y

/-- The action of an isomorphism on terms. -/
def Tm.isoMap {X Y : Ty Γ} (i : Ty.Iso X Y) (t : Tm Γ X) : Tm Γ Y where
  V := fun p γ => i.to p γ (t.V p γ)
  R := fun r => i.to_R r (t.R r)

variable (A : Ty Γ) (B : Ty (ext Γ A)) (σ : Hom Δ Γ)

end StabilityIso

/-! ## The identity type -/

section Id

variable {Γ Δ : Ctx K}

/-- The identity type of two terms: the setoid equality of their values at each stage. -/
def Ty.id {A : Ty Γ} (a b : Tm Γ A) : Ty Γ where
  V := fun p γ => Proof.{u} (A.R (Γ.R_refl p γ) (a.V p γ) (b.V p γ))
  R := fun _ _ _ => True
  R_refl := fun _ _ _ => trivial
  R_symm := fun _ => trivial
  R_trans := fun _ _ => trivial
  res := fun r e => ⟨⟨A.R_func (a.R r) (A.R_trans e.down.down (b.R r))⟩⟩
  res_R := fun _ _ => trivial
  R_func := fun _ _ => trivial

theorem Ty.id_sub {A : Ty Γ} (a b : Tm Γ A) (σ : Hom Δ Γ) :
    (Ty.id a b).sub σ = Ty.id (a.sub σ) (b.sub σ) := rfl

/-- Symmetry. -/
def Tm.idSymm {A : Ty Γ} {a b : Tm Γ A} (e : Tm Γ (Ty.id a b)) : Tm Γ (Ty.id b a) where
  V := fun p γ => ⟨⟨A.R_symm (e.V p γ).down.down⟩⟩
  R := fun _ => trivial

/-- Transitivity. -/
def Tm.idTrans {A : Ty Γ} {a b c : Tm Γ A} (e : Tm Γ (Ty.id a b)) (e' : Tm Γ (Ty.id b c)) :
    Tm Γ (Ty.id a c) where
  V := fun p γ => ⟨⟨A.R_trans (e.V p γ).down.down (e'.V p γ).down.down⟩⟩
  R := fun _ => trivial

variable {A : Ty Γ} {B : Ty (ext Γ A)}

/-- η for the product, as an identity of the model: a natural Kripke function is determined by
its values at its own stage. -/
def Tm.lam_app_id (f : Tm Γ (Ty.pi A B)) : Tm Γ (Ty.id (Tm.lam (Tm.app f)) f) where
  V := fun _ _ => ⟨⟨fun s _ γ'' r' a =>
    B.R_symm (f.R r' s (K.refl s) γ'' (Γ.R_refl s γ'') a)⟩⟩
  R := fun _ => trivial

end Id

end Sheaf
