/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Topology

/-!
# Sheaves

Let `j` be a topology on a preorder `K`. A cover of a stage (`Cover`) is a dense sieve whose membership has witnesses as data
(`Wit`, trees of stages); every dense sieve gives covers. The witnesses let a composite cover remember the stage it comes
from, so that no choice of a stage is needed in the plus construction.

A family of a type `A` over a cover (`Fam`) has an element of `A` for every witness; it is compatible (`Fam.Compat`) when its
values are related along the edges below the cover, and `a` is an amalgamation (`Fam.Amalg`) when `a` restricts to each
value. A type is separated (`Ty.Separated`) when elements with related restrictions to a dense sieve are related. It is a
sheaf (`Ty.IsSheaf`) when it is separated and every compatible family over a cover has a given amalgamation, which is then
unique up to the equality of the setoid (`Ty.IsSheaf.amalg_unique`).

* `Ty.IsSheaf.sub`, `Ty.IsSheaf.ofIso`: sheaves are stable under substitution and isomorphism.
* `Ty.IsSheaf.pi`, `Ty.IsSheaf.sigma`, `Ty.IsSheaf.id`: they are closed under `Π` into a sheaf, `Σ` and identity types.
* `Ty.IsSheaf.omegaClosed`: the closed sieves form a sheaf.

See S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Chapter V, and T. Coquand, F. Ruch and C. Sattler,
*Constructive sheaf models of type theory*, 2021.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid)

variable {K : BasePreorder.{u}} [Topology K]

omit [Topology K] in
/-- An edge between restrictions of `γ` along `k : s ≤ q`. -/
theorem Ctx.res_edge (Γ : Ctx K) {p q s : K.P} (h : K.le q p) (k : K.le s q) (h₂ : K.le s p)
    {γ : Γ.V p} {γ' : Γ.V q} {γ'' : Γ.V s} (r : Γ.R h γ γ') (r₂ : Γ.R h₂ γ γ'') :
    Γ.R k γ' γ'' :=
  Γ.R_trans (Γ.res_R k γ') (Γ.R_func (Γ.R_trans r (Γ.res_R k γ')) r₂)

/-! ## Covers -/

/-- Witnesses of membership in a cover: binary trees of stages. A composite cover records the
stage it comes from and the witnesses of its parts (`Wit.node`). -/
inductive Wit (K : BasePreorder.{u}) : Type u where
  /-- The empty witness. -/
  | leaf : Wit K
  /-- A stage with two witnesses. -/
  | node (q : K.P) (l r : Wit K) : Wit K

/-- A dense cover of `p`: a sieve whose membership has witnesses (data), upward closed by a map
of witnesses, with a witness below every stage below `p`. Witnesses as data let a composite cover
remember the stage it comes from; a dense sieve is a cover with any witness (`Sieve.toCover`). -/
structure Cover (K : BasePreorder.{u}) [Topology K] (p : K.P) : Type u where
  /-- `W q h w`: `w` witnesses that `q` is in the cover. -/
  W : ∀ q, K.le q p → Wit K → Prop
  /-- The upward map of witnesses. -/
  monoW : ∀ q s (h : K.le q p), K.le s q → (w : Wit K) → W q h w → Wit K
  /-- Upward closure. -/
  monoW_spec : ∀ q s (h : K.le q p) (h' : K.le s q) w (hw : W q h w),
    W s (K.trans h' h) (monoW q s h h' w hw)
  /-- Density: the sieve of the stages with a witness is dense. -/
  denseW : Sieve.Dense (⟨fun q h => Nonempty {w : Wit K // W q h w},
    fun q s h h' x => x.elim fun m => ⟨⟨monoW q s h h' m.1 m.2, monoW_spec q s h h' m.1 m.2⟩⟩⟩ :
      Sieve K p)

/-- The witnesses of membership of `q`. -/
abbrev Cover.C {p : K.P} (C : Cover K p) (q : K.P) (h : K.le q p) : Type u :=
  {w : Wit K // C.W q h w}

/-- Upward closure on witnesses. -/
def Cover.mono {p : K.P} (C : Cover K p) (q s : K.P) (h : K.le q p) (h' : K.le s q)
    (m : C.C q h) : C.C s (K.trans h' h) :=
  ⟨C.monoW q s h h' m.1 m.2, C.monoW_spec q s h h' m.1 m.2⟩

/-- The sieve of the stages with a witness. -/
def Cover.sieve {p : K.P} (C : Cover K p) : Sieve K p :=
  ⟨fun q h => Nonempty (C.C q h), fun q s h h' x => x.elim fun m => ⟨C.mono q s h h' m⟩⟩

theorem Cover.sieve_dense {p : K.P} (C : Cover K p) : C.sieve.Dense :=
  C.denseW

/-- The restriction of a cover. -/
def Cover.res {p q : K.P} (h : K.le q p) (C : Cover K p) : Cover K q where
  W := fun s k => C.W s (K.trans k h)
  monoW := fun s t k k' => C.monoW s t (K.trans k h) k'
  monoW_spec := fun s t k k' => C.monoW_spec s t (K.trans k h) k'
  denseW := C.sieve_dense.res h

/-- A dense sieve as a cover with any witness. -/
def Sieve.toCover {p : K.P} (S : Sieve K p) (hS : S.Dense) : Cover K p where
  W := fun q h _ => S.1 q h
  monoW := fun _ _ _ _ w _ => w
  monoW_spec := fun q s h h' _ m => S.2 q s h h' m
  denseW := by
    refine Sieve.Dense.mono hS ?_
    exact fun _ _ m => ⟨⟨.leaf, m⟩⟩

/-- The maximal cover. -/
def Cover.top (p : K.P) : Cover K p where
  W := fun _ _ _ => True
  monoW := fun _ _ _ _ w _ => w
  monoW_spec := fun _ _ _ _ _ _ => trivial
  denseW := by
    refine Sieve.Dense.mono (Sieve.top_dense p) ?_
    exact fun _ _ _ => ⟨⟨.leaf, trivial⟩⟩

/-! ## Families, compatibility, amalgamation -/

section Fam

variable {Γ : Ctx K}

/-- A family of elements of `A` over a cover `C` of `p`, at `γ : Γ.V p`. -/
abbrev Fam (A : Ty Γ) {p : K.P} (γ : Γ.V p) (C : Cover K p) : Type u :=
  ∀ q (h : K.le q p), C.C q h → ∀ γ' : Γ.V q, Γ.R h γ γ' → A.V q γ'

/-- Compatibility: the values are related along every edge below the cover, for any
witnesses. -/
abbrev Fam.Compat {A : Ty Γ} {p : K.P} {γ : Γ.V p} {C : Cover K p} (x : Fam A γ C) : Prop :=
  ∀ q s (h : K.le q p) (h' : K.le s q) (m : C.C q h) (m' : C.C s (K.trans h' h)) (γ' : Γ.V q)
    (γ'' : Γ.V s) (r : Γ.R h γ γ') (r' : Γ.R h' γ' γ''),
    A.R r' (x q h m γ' r) (x s (K.trans h' h) m' γ'' (Γ.R_trans r r'))

/-- `a` amalgamates the family: it restricts to each value. -/
abbrev Fam.Amalg {A : Ty Γ} {p : K.P} {γ : Γ.V p} {C : Cover K p} (x : Fam A γ C)
    (a : A.V p γ) : Prop :=
  ∀ q (h : K.le q p) (m : C.C q h) (γ' : Γ.V q) (r : Γ.R h γ γ'), A.R r a (x q h m γ' r)

/-- The family of restrictions of an element. -/
def Fam.ofElem (A : Ty Γ) {p : K.P} {γ : Γ.V p} (C : Cover K p) (a : A.V p γ) : Fam A γ C :=
  fun _ _ _ _ r => A.res r a

theorem Fam.ofElem_compat (A : Ty Γ) {p : K.P} {γ : Γ.V p} (C : Cover K p) (a : A.V p γ) :
    Fam.Compat (Fam.ofElem A C a) :=
  fun _ _ _ _ _ _ _ _ r r' =>
    A.R_trans (A.res_R r' _) (A.R_func (A.R_trans (A.res_R r a) (A.res_R r' _)) (A.res_R _ a))

end Fam

/-! ## Separated types and sheaves -/

section Sheaf

variable {Γ Δ : Ctx K}

/-- Separatedness: elements whose restrictions to a dense sieve are related are related. -/
def Ty.Separated (A : Ty Γ) : Prop :=
  ∀ p (γ : Γ.V p) (S : Sieve K p), S.Dense → ∀ a b : A.V p γ,
    (∀ q (h : K.le q p), S.1 q h → ∀ (γ' : Γ.V q) (r : Γ.R h γ γ') (a' b' : A.V q γ'),
      A.R r a a' → A.R r b b' → A.R (Γ.R_refl q γ') a' b') →
    A.R (Γ.R_refl p γ) a b

/-- A sheaf: separated, with a chosen amalgamation of every compatible
family over a dense cover. -/
structure Ty.IsSheaf (A : Ty Γ) : Type u where
  /-- Separatedness. -/
  separated : A.Separated
  /-- The amalgamation. -/
  glue : ∀ p (γ : Γ.V p) (C : Cover K p) (x : Fam A γ C), Fam.Compat x → A.V p γ
  /-- It amalgamates. -/
  glue_amalg : ∀ p (γ : Γ.V p) (C : Cover K p) (x : Fam A γ C) (c : Fam.Compat x),
    Fam.Amalg x (glue p γ C x c)

variable {A : Ty Γ}

/-- Separatedness along an edge: an element at `p` and one at `q` whose restrictions to a dense
sieve on `q` are related are related along the edge. -/
theorem Ty.Separated.R_of (hA : A.Separated) {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q}
    (r : Γ.R h γ γ') {a : A.V p γ} {b : A.V q γ'} (S : Sieve K q) (hS : S.Dense)
    (H : ∀ t (k : K.le t q), S.1 t k → ∀ (γt : Γ.V t) (e : Γ.R k γ' γt) (a' b' : A.V t γt),
      A.R (Γ.R_trans r e) a a' → A.R e b b' → A.R (Γ.R_refl t γt) a' b') :
    A.R r a b :=
  A.R_trans (A.res_R r a) (hA q γ' S hS (A.res r a) b
    (fun t k m γt e _ _ ha hb => H t k m γt e _ _ (A.R_trans (A.res_R r a) ha) hb))

/-- Amalgamations are unique up to the setoid equality. -/
theorem Ty.Separated.amalg_unique (hA : A.Separated) {p : K.P} {γ : Γ.V p} {C : Cover K p}
    {x : Fam A γ C} {a b : A.V p γ} (ha : Fam.Amalg x a) (hb : Fam.Amalg x b) :
    A.R (Γ.R_refl p γ) a b :=
  hA p γ C.sieve C.sieve_dense a b fun q h m γ' r _ _ ea eb =>
    m.elim fun m => A.R_trans (A.R_func ea (ha q h m γ' r)) (A.R_func (hb q h m γ' r) eb)

/-- The amalgamation is unique up to the setoid equality. -/
theorem Ty.IsSheaf.amalg_unique (hA : A.IsSheaf) {p : K.P} {γ : Γ.V p} {C : Cover K p}
    (x : Fam A γ C) (c : Fam.Compat x) {a : A.V p γ} (ha : Fam.Amalg x a) :
    A.R (Γ.R_refl p γ) a (hA.glue p γ C x c) :=
  hA.separated.amalg_unique ha (hA.glue_amalg p γ C x c)

/-! ## Substitution and isomorphism -/

/-- The family of `A` at `σ δ` given by a family of `A.sub σ` at `δ`: the value at the chosen
restriction of `δ`, transported to the given restriction of `σ δ`. -/
def subFam (σ : Hom Δ Γ) {p : K.P} {δ : Δ.V p} {C : Cover K p} (x : Fam (A.sub σ) δ C) :
    Fam A (σ.map p δ) C :=
  fun q h m _ r => A.res (Γ.R_func (σ.rel (Δ.res_R h δ)) r) (x q h m (Δ.res h δ) (Δ.res_R h δ))

theorem subFam_compat (σ : Hom Δ Γ) {p : K.P} {δ : Δ.V p} {C : Cover K p}
    {x : Fam (A.sub σ) δ C} (c : Fam.Compat x) : Fam.Compat (subFam σ x) :=
  fun q s h h' m m' _ _ _ _ =>
    A.R_trans (A.R_trans (A.R_symm (A.res_R _ _))
      (c q s h h' m m' (Δ.res h δ) (Δ.res (K.trans h' h) δ) (Δ.res_R h δ)
        (Ctx.res_edge Δ h h' (K.trans h' h) (Δ.res_R h δ) (Δ.res_R _ δ))))
      (A.res_R _ _)

/-- Sheaves are stable under substitution. -/
def Ty.IsSheaf.sub (hA : A.IsSheaf) (σ : Hom Δ Γ) : (A.sub σ).IsSheaf where
  separated := by
    intro p δ S hS a b H
    refine hA.separated p (σ.map p δ) S hS a b fun q h m γ' r a' b' ha hb => ?_
    have H' := H q h m (Δ.res h δ) (Δ.res_R h δ) (A.res (σ.rel (Δ.res_R h δ)) a)
      (A.res (σ.rel (Δ.res_R h δ)) b) (A.res_R _ a) (A.res_R _ b)
    exact A.R_trans (A.R_trans (A.R_func ha (A.res_R (σ.rel (Δ.res_R h δ)) a)) H')
      (A.R_func (A.res_R (σ.rel (Δ.res_R h δ)) b) hb)
  glue := fun p δ C x c => hA.glue p (σ.map p δ) C (subFam σ x) (subFam_compat σ c)
  glue_amalg := by
    intro p δ C x c q h m δ' r
    have a := hA.glue_amalg p (σ.map p δ) C (subFam σ x) (subFam_compat σ c) q h m
      (σ.map q δ') (σ.rel r)
    have e : Δ.R (K.refl q) (Δ.res h δ) δ' := Δ.R_func (Δ.res_R h δ) r
    exact A.R_trans (A.R_trans a (A.R_symm (A.res_R _ _)))
      (c q q h (K.refl q) m m (Δ.res h δ) δ' (Δ.res_R h δ) e)

/-- Sheaves are stable under isomorphism. -/
def Ty.IsSheaf.ofIso {B : Ty Γ} (i : Ty.Iso A B) (hA : A.IsSheaf) : B.IsSheaf where
  separated := by
    intro p γ S hS a b H
    have hab : A.R (Γ.R_refl p γ) (i.inv p γ a) (i.inv p γ b) := by
      refine hA.separated p γ S hS _ _ fun q h m γ' r a' b' ha hb => ?_
      have H' := H q h m γ' r (i.to q γ' a') (i.to q γ' b')
        (B.R_trans (B.R_symm (i.to_inv p γ a)) (i.to_R r ha))
        (B.R_trans (B.R_symm (i.to_inv p γ b)) (i.to_R r hb))
      exact A.R_trans (A.R_trans (A.R_symm (i.inv_to q γ' a')) (i.inv_R _ H')) (i.inv_to q γ' b')
    exact B.R_trans (B.R_trans (B.R_symm (i.to_inv p γ a)) (i.to_R _ hab)) (i.to_inv p γ b)
  glue := fun p γ C x c =>
    i.to p γ (hA.glue p γ C (fun q h m γ' r => i.inv q γ' (x q h m γ' r))
      (fun q s h h' m m' γ' γ'' r r' => i.inv_R r' (c q s h h' m m' γ' γ'' r r')))
  glue_amalg := fun p γ C x c q h m γ' r =>
    B.R_trans (i.to_R r (hA.glue_amalg p γ C _ _ q h m γ' r)) (i.to_inv q γ' _)

/-- The amalgamation over a dense sieve, through the cover with any witness. -/
def Ty.IsSheaf.glueOfSieve (hA : A.IsSheaf) {p : K.P} (γ : Γ.V p) (S : Sieve K p) (hS : S.Dense)
    (x : ∀ q (h : K.le q p), S.1 q h → ∀ γ' : Γ.V q, Γ.R h γ γ' → A.V q γ')
    (c : ∀ q s (h : K.le q p) (h' : K.le s q) (m : S.1 q h) (γ' : Γ.V q) (γ'' : Γ.V s)
      (r : Γ.R h γ γ') (r' : Γ.R h' γ' γ''),
      A.R r' (x q h m γ' r) (x s (K.trans h' h) (S.2 q s h h' m) γ'' (Γ.R_trans r r'))) :
    A.V p γ :=
  hA.glue p γ (Sieve.toCover S hS) (fun q h m => x q h m.2)
    (fun q s h h' m _ γ' γ'' r r' => c q s h h' m.2 γ' γ'' r r')

end Sheaf

/-! ## Dependent products into a sheaf -/

section Pi

variable {Γ : Ctx K} {A : Ty Γ} {B : Ty (ext Γ A)}

/-- The family of values at `(s, ⟨γs, a⟩)` of a family of Kripke functions. -/
def piGlueFam {p : K.P} {γ : Γ.V p} {C : Cover K p} (x : Fam (Ty.pi A B) γ C) {s : K.P}
    (hs : K.le s p) (γs : Γ.V s) (rs : Γ.R hs γ γs) (a : A.V s γs) :
    Fam B (Γ := ext Γ A) ⟨γs, a⟩ (Cover.res hs C) :=
  fun t ht m x' e =>
    (x t (K.trans ht hs) m x'.1 (Γ.R_trans rs e.fst)).1 t (K.refl t) x'.1 (Γ.R_refl t x'.1) x'.2

theorem piGlueFam_compat {p : K.P} {γ : Γ.V p} {C : Cover K p} {x : Fam (Ty.pi A B) γ C}
    (c : Fam.Compat x) {s : K.P} (hs : K.le s p) (γs : Γ.V s) (rs : Γ.R hs γ γs)
    (a : A.V s γs) : Fam.Compat (piGlueFam x hs γs rs a) := by
  intro t u ht h' m m' x' x'' e e'
  exact B.R_trans
    ((x t (K.trans ht hs) m x'.1 (Γ.R_trans rs e.fst)).2 t u (K.refl t) h' x'.1 x''.1
      (Γ.R_refl t x'.1) e'.fst x'.2 x''.2 e'.snd)
    (c t u (K.trans ht hs) h' m m' x'.1 x''.1 (Γ.R_trans rs e.fst) e'.fst u (K.refl u) x''.1
      (Γ.R_refl u x''.1) x''.2)

variable (hB : B.IsSheaf)

/-- The amalgamated Kripke function: at each later stage, the amalgamation in `B`. -/
def piGlueF {p : K.P} {γ : Γ.V p} {C : Cover K p} (x : Fam (Ty.pi A B) γ C)
    (c : Fam.Compat x) : Ty.PiF A B p γ :=
  fun s hs γs rs a => hB.glue s ⟨γs, a⟩ (Cover.res hs C) (piGlueFam x hs γs rs a)
    (piGlueFam_compat c hs γs rs a)

theorem piGlueF_nat {p : K.P} {γ : Γ.V p} {C : Cover K p} (x : Fam (Ty.pi A B) γ C)
    (c : Fam.Compat x) : Ty.PiNat A B (piGlueF hB x c) := by
  intro q s h h' γ' γ'' r r' a a' ra
  refine hB.separated.R_of (edge r' ra) (Cover.res (K.trans h' h) C).sieve (Cover.sieve_dense _) ?_
  intro t k m x' e b₁ b₂ hb₁ hb₂
  obtain ⟨m⟩ := m
  have aq := hB.glue_amalg q ⟨γ', a⟩ (Cover.res h C) (piGlueFam x h γ' r a)
    (piGlueFam_compat c h γ' r a) t (K.trans k h') m x' ((ext Γ A).R_trans (edge r' ra) e)
  have as := hB.glue_amalg s ⟨γ'', a'⟩ (Cover.res (K.trans h' h) C)
    (piGlueFam x (K.trans h' h) γ'' (Γ.R_trans r r') a')
    (piGlueFam_compat c (K.trans h' h) γ'' (Γ.R_trans r r') a') t k m x' e
  exact B.R_trans (B.R_func hb₁ aq) (B.R_func as hb₂)

/-- The amalgamation of a family of natural Kripke functions. -/
def piGlue {p : K.P} {γ : Γ.V p} {C : Cover K p} (x : Fam (Ty.pi A B) γ C)
    (c : Fam.Compat x) : Ty.PiV A B p γ :=
  ⟨piGlueF hB x c, piGlueF_nat hB x c⟩

/-- Π into a sheaf is a sheaf (for any domain). -/
def Ty.IsSheaf.pi : (Ty.pi A B).IsSheaf where
  separated := by
    intro p γ S hS f g H s h' γ'' r' a
    refine hB.separated s ⟨γ'', a⟩ (Sieve.res h' S) (hS.res h') _ _ ?_
    intro t k m x' e b₁ b₂ hb₁ hb₂
    have Hfg := H t (K.trans k h') m x'.1 (Γ.R_trans r' e.fst)
      ((Ty.pi A B).res (Γ.R_trans r' e.fst) f) ((Ty.pi A B).res (Γ.R_trans r' e.fst) g)
      ((Ty.pi A B).res_R _ f) ((Ty.pi A B).res_R _ g) t (K.refl t) x'.1 (Γ.R_refl t x'.1) x'.2
    have nf := f.2 s t h' k γ'' x'.1 r' e.fst a x'.2 e.snd
    have ng := g.2 s t h' k γ'' x'.1 r' e.fst a x'.2 e.snd
    exact B.R_trans (B.R_trans (B.R_func hb₁ nf) Hfg) (B.R_func ng hb₂)
  glue := fun _ _ _ x c => piGlue hB x c
  glue_amalg := by
    intro p γ C x c q h m γ' r s h' γ'' r' a
    have ms : C.C s (K.trans h' h) := C.mono q s h h' m
    have am := hB.glue_amalg s ⟨γ'', a⟩ (Cover.res (K.trans h' h) C)
      (piGlueFam x (K.trans h' h) γ'' (Γ.R_trans r r') a)
      (piGlueFam_compat c _ γ'' (Γ.R_trans r r') a) s (K.refl s) ms ⟨γ'', a⟩
      ((ext Γ A).R_refl s ⟨γ'', a⟩)
    exact B.R_trans am
      (B.R_symm (c q s h h' m ms γ' γ'' r r' s (K.refl s) γ'' (Γ.R_refl s γ'') a))

end Pi

/-! ## Dependent sums of sheaves -/

section Sigma

variable {Γ : Ctx K} {A : Ty Γ} {B : Ty (ext Γ A)}

/-- The family of first components. -/
def sigFst {p : K.P} {γ : Γ.V p} {C : Cover K p} (x : Fam (Ty.sigma A B) γ C) : Fam A γ C :=
  fun q h m γ' r => (x q h m γ' r).1

theorem sigFst_compat {p : K.P} {γ : Γ.V p} {C : Cover K p} {x : Fam (Ty.sigma A B) γ C}
    (c : Fam.Compat x) : Fam.Compat (sigFst x) :=
  fun q s h h' m m' γ' γ'' r r' => (c q s h h' m m' γ' γ'' r r').fst

/-- The family of second components over an amalgamation `a` of the first components,
transported to the given restrictions of `⟨γ, a⟩`. -/
def sigSnd {p : K.P} {γ : Γ.V p} {C : Cover K p} (x : Fam (Ty.sigma A B) γ C) {a : A.V p γ}
    (ha : Fam.Amalg (sigFst x) a) : Fam B (Γ := ext Γ A) ⟨γ, a⟩ C :=
  fun q h m x' e =>
    B.res (edge (Γ.R_refl q x'.1) (A.R_func (ha q h m x'.1 e.fst) e.snd)) (x q h m x'.1 e.fst).2

theorem sigSnd_compat {p : K.P} {γ : Γ.V p} {C : Cover K p} {x : Fam (Ty.sigma A B) γ C}
    (c : Fam.Compat x) {a : A.V p γ} (ha : Fam.Amalg (sigFst x) a) :
    Fam.Compat (sigSnd x ha) :=
  fun q s h h' m m' x' x'' e e' =>
    B.R_trans (B.R_trans (B.R_symm (B.res_R _ _))
      (c q s h h' m m' x'.1 x''.1 e.fst e'.fst).snd) (B.res_R _ _)

variable (hA : A.IsSheaf) (hB : B.IsSheaf)

/-- Σ of sheaves is a sheaf. -/
def Ty.IsSheaf.sigma : (Ty.sigma A B).IsSheaf where
  separated := by
    intro p γ S hS a b H
    have h₁ : A.R (Γ.R_refl p γ) a.1 b.1 := by
      refine hA.separated p γ S hS _ _ fun q h m γ' r a' b' ha hb => ?_
      exact (H q h m γ' r ⟨a', B.res (edge r ha) a.2⟩ ⟨b', B.res (edge r hb) b.2⟩
        ⟨ha, B.res_R _ _⟩ ⟨hb, B.res_R _ _⟩).fst
    refine ⟨h₁, hB.separated.R_of (edge (Γ.R_refl p γ) h₁) S hS ?_⟩
    intro t k m x' e a' b' ha hb
    exact (H t k m x'.1 e.fst ⟨x'.2, a'⟩ ⟨x'.2, b'⟩ ⟨A.R_trans h₁ e.snd, ha⟩
      ⟨e.snd, hb⟩).snd
  glue := fun p γ C x c =>
    ⟨hA.glue p γ C (sigFst x) (sigFst_compat c),
      hB.glue p ⟨γ, _⟩ C (sigSnd x (hA.glue_amalg p γ C (sigFst x) (sigFst_compat c)))
        (sigSnd_compat c _)⟩
  glue_amalg := by
    intro p γ C x c q h m γ' r
    have ha := hA.glue_amalg p γ C (sigFst x) (sigFst_compat c)
    refine ⟨ha q h m γ' r, ?_⟩
    have hb := hB.glue_amalg _ _ C (sigSnd x ha) (sigSnd_compat c ha) q h m
      ⟨γ', (x q h m γ' r).1⟩ (edge r (ha q h m γ' r))
    exact B.R_trans hb (B.R_symm (B.res_R _ _))

end Sigma

/-! ## Identity types of separated types -/

section Id

variable {Γ : Ctx K} {A : Ty Γ}

/-- The identity type of a separated type is a sheaf. -/
def Ty.IsSheaf.id (hA : A.Separated) (a b : Tm Γ A) : (Ty.id a b).IsSheaf where
  separated := fun _ _ _ _ _ _ _ => trivial
  glue := fun p γ C x _ => ⟨⟨hA p γ C.sieve C.sieve_dense (a.V p γ) (b.V p γ)
    fun q h m γ' r _ _ ha hb => m.elim fun m =>
      A.R_trans (A.R_trans (A.R_func ha (a.R r)) (x q h m γ' r).down.down)
        (A.R_func (b.R r) hb)⟩⟩
  glue_amalg := fun _ _ _ _ _ _ _ _ _ _ => trivial

end Id

/-! ## The closed sieves form a sheaf -/

section OmegaJ

variable {Γ : Ctx K}

/-- The amalgamation of a family of closed sieves: the stages `t` such that every value of the
family at a stage below `t` holds at its own stage. -/
def glueSieve {p : K.P} {γ : Γ.V p} {C : Cover K p} (x : Fam (Ty.omegaClosed Γ) γ C) :
    Sieve K p :=
  ⟨fun t ht => ∀ u (hu : K.le u t) (m : C.C u (K.trans hu ht)) (γu : Γ.V u)
      (r : Γ.R (K.trans hu ht) γ γu), (x u (K.trans hu ht) m γu r).1.1 u (K.refl u),
    fun _ _ _ ht' H u hu m γu r => H u (K.trans hu ht') m γu r⟩

theorem glueSieve_closed {p : K.P} {γ : Γ.V p} {C : Cover K p} {x : Fam (Ty.omegaClosed Γ) γ C}
    (c : Fam.Compat x) (t : K.P) (ht : K.le t p) (J : (Topology.j (glueSieve x)).1 t ht) :
    (glueSieve x).1 t ht := by
  intro u hu m γu r
  refine (x u _ m γu r).2 u (K.refl u) ?_
  have Ju : (Topology.j (Sieve.res (K.trans hu ht) (glueSieve x))).1 u (K.refl u) :=
    (Topology.j_res _ _ _).mpr ((Topology.j (glueSieve x)).2 t u ht hu J)
  refine Topology.mono _ _ (fun v kv Gv => ?_) u (K.refl u) Ju
  have mv : C.C v (K.trans (K.trans (K.refl v) kv) (K.trans hu ht)) :=
    C.mono u v _ (K.trans (K.refl v) kv) m
  have Tv := Gv v (K.refl v) mv (Γ.res (K.trans (K.refl v) kv) γu)
    (Γ.R_trans r (Γ.res_R _ γu))
  exact (c u v _ (K.trans (K.refl v) kv) m mv γu _ r (Γ.res_R _ γu) v (K.refl v)).mpr Tv

/-- The closed sieves form a sheaf. -/
def Ty.IsSheaf.omegaClosed : (Ty.omegaClosed Γ).IsSheaf where
  separated := by
    intro p γ S hS U W H
    have agree : ∀ q (h : K.le q p), S.1 q h → (U.1.1 q h ↔ W.1.1 q h) := fun q h m =>
      H q h m (Γ.res h γ) (Γ.res_R h γ) ((Ty.omegaClosed Γ).res (Γ.res_R h γ) U)
        ((Ty.omegaClosed Γ).res (Γ.res_R h γ) W) ((Ty.omegaClosed Γ).res_R _ U)
        ((Ty.omegaClosed Γ).res_R _ W) q (K.refl q)
    have dir : ∀ (U W : (Ty.omegaClosed Γ).V p γ),
        (∀ q (h : K.le q p), S.1 q h → U.1.1 q h → W.1.1 q h) →
        ∀ s (h' : K.le s p), U.1.1 s h' → W.1.1 s h' := by
      intro U W ag s h' Us
      refine W.2 s h' (Topology.mono (Sieve.and S U.1) W.1 (fun q h mm => ag q h mm.1 mm.2) s h'
        (Topology.meet S U.1 s h' ((Topology.j S).2 p s (K.refl p) h' hS) (Topology.unit U.1 s h' Us)))
    exact fun s h' => ⟨dir U W (fun q h m => (agree q h m).mp) s h',
      dir W U (fun q h m => (agree q h m).mpr) s h'⟩
  glue := fun _ _ _ x c => ⟨glueSieve x, glueSieve_closed c⟩
  glue_amalg := by
    intro p γ C x c q h m γ' r s h'
    constructor
    · intro Gs
      have ms : C.C s (K.trans (K.trans (K.refl s) h') h) := C.mono q s h (K.trans (K.refl s) h') m
      have Ts := Gs s (K.refl s) ms (Γ.res (K.trans (K.refl s) h') γ')
        (Γ.R_trans r (Γ.res_R _ γ'))
      exact (c q s h (K.trans (K.refl s) h') m ms γ' _ r (Γ.res_R _ γ') s (K.refl s)).mpr Ts
    · intro Tqs u hu m' γu ru
      have e : Γ.R (K.trans hu h') γ' γu :=
        Ctx.res_edge Γ h (K.trans hu h') (K.trans hu (K.trans h' h)) r ru
      exact (c q u h (K.trans hu h') m m' γ' γu r e u (K.refl u)).mp
        ((x q h m γ' r).1.2 s u h' hu Tqs)

end OmegaJ

end Sheaf
