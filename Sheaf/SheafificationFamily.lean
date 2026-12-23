/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Isomorphism

/-!
# Sheafification of a family

For a family `B` over `A`, `Ty.plusDep B` is a family over `Ty.plus A`. Over a compatible family `F` of `A` on a cover `C`, an
element is a cover that refines `C` and a compatible family of elements of `B` over the values of `F` (`PlusDepEl`). Two
elements are related when their values are related on a dense sieve (`PlusDepR`). An element is restricted by refining its
cover to the stages where the two families of `A` agree, so no amalgamation and no choice is needed.

* `Ty.sheafDep B`: the sheafification of `B`, a family over `Ty.sheafify A`; it is a sheaf (`Ty.IsSheaf.sheafDep`).
* `Ty.plusDepEtaIso`: if `B` is a sheaf, `Ty.plusDep B` restricted along the unit is isomorphic to `B`.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid)

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx K} {A : Ty Γ}

/-! ## Elements and relation -/

/-- An element of the dependent plus construction over a compatible family `F`: a cover refining
that of `F` and a compatible family of elements of `B` over the values of `F`. -/
structure PlusDepEl (B : Ty (ext Γ A)) {p : K.P} {γ : Γ.V p} (F : PlusEl A p γ) : Type u where
  /-- The cover. -/
  D : Cover K p
  /-- It refines the cover of `F`. -/
  π : ∀ t (k : K.le t p), D.C t k → F.C.C t k
  /-- The family. -/
  y : ∀ t (k : K.le t p) (m : D.C t k) (γt : Γ.V t) (rt : Γ.R k γ γt),
    B.V t ⟨γt, F.x t k (π t k m) γt rt⟩
  /-- It is compatible. -/
  c : ∀ t s (k : K.le t p) (k' : K.le s t) (m : D.C t k) (m' : D.C s (K.trans k' k))
    (γt : Γ.V t) (γs : Γ.V s) (rt : Γ.R k γ γt) (rs : Γ.R k' γt γs),
    B.R (edge rs (F.c t s k k' (π t k m) (π s _ m') γt γs rt rs))
      (y t k m γt rt) (y s (K.trans k' k) m' γs (Γ.R_trans rt rs))

variable (B : Ty (ext Γ A))

/-- Two elements over `F` and `G` are related along an edge when, on a dense sieve, their values
over related values of `F` and `G` are related. -/
def PlusDepR {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
    {F : PlusEl A p γ} {G : PlusEl A q γ'} (Y : PlusDepEl B F) (Z : PlusDepEl B G) : Prop :=
  ∃ T : Sieve K q, T.Dense ∧ ∀ t (k : K.le t q), T.1 t k → ∀ (mY : Y.D.C t (K.trans k h))
    (mZ : Z.D.C t k) (γt : Γ.V t) (rt : Γ.R k γ' γt)
    (a : A.R (Γ.R_refl t γt) (F.x t (K.trans k h) (Y.π t _ mY) γt (Γ.R_trans r rt))
      (G.x t k (Z.π t k mZ) γt rt)),
    B.R (edge (Γ.R_refl t γt) a) (Y.y t _ mY γt (Γ.R_trans r rt)) (Z.y t k mZ γt rt)

variable {B}

/-! ## Restriction -/

section Res

variable {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
  {F : PlusEl A p γ} {G : PlusEl A q γ'} (Y : PlusDepEl B F)

include r Y

/-- Membership in the restricted cover: a witness of the cover of `Y`, one of the cover of `G`,
and agreement of the values of `F` and `G` there. -/
structure ResW (t : K.P) (k : K.le t q) (d g : Wit K) : Prop where
  /-- The witness of the cover of `Y`. -/
  hd : Y.D.W t (K.trans k h) d
  /-- The witness of the cover of `G`. -/
  hg : G.C.W t k g
  /-- The values agree. -/
  ha : ∀ γt (rt : Γ.R k γ' γt), A.R (Γ.R_refl t γt)
    (F.x t (K.trans k h) (Y.π t _ ⟨d, hd⟩) γt (Γ.R_trans r rt)) (G.x t k ⟨g, hg⟩ γt rt)

/-- The witness predicate of the restricted cover. -/
def resCoverW (t : K.P) (k : K.le t q) : Wit K → Prop
  | .leaf => False
  | .node _ d g => ResW r Y (G := G) t k d g

/-- The upward map of witnesses of the restricted cover. -/
def resCoverMono (t s : K.P) (k : K.le t q) (k' : K.le s t) :
    (w : Wit K) → resCoverW r Y (G := G) t k w → Wit K
  | .leaf, hw => hw.elim
  | .node z d g, hw => .node z (Y.D.monoW t s _ k' d hw.hd) (G.C.monoW t s k k' g hw.hg)

/-- Agreement of values is inherited by later stages. -/
theorem resW_mono {t s : K.P} {k : K.le t q} (k' : K.le s t) {d g : Wit K}
    (hw : ResW r Y (G := G) t k d g) :
    ResW r Y (G := G) s (K.trans k' k) (Y.D.monoW t s _ k' d hw.hd)
      (G.C.monoW t s k k' g hw.hg) := by
  refine ⟨Y.D.monoW_spec t s _ k' d hw.hd, G.C.monoW_spec t s k k' g hw.hg, fun γs rs => ?_⟩
  have rt : Γ.R k γ' (Γ.res k γ') := Γ.res_R k γ'
  have rs' : Γ.R k' (Γ.res k γ') γs := Ctx.res_edge Γ k k' (K.trans k' k) rt rs
  have a₁ := F.c t s (K.trans k h) k' (Y.π t _ ⟨d, hw.hd⟩) (Y.π s _ (Y.D.mono t s _ k' ⟨d, hw.hd⟩))
    (Γ.res k γ') γs (Γ.R_trans r rt) rs'
  have a₃ := G.c t s k k' ⟨g, hw.hg⟩ (G.C.mono t s k k' ⟨g, hw.hg⟩) (Γ.res k γ') γs rt rs'
  exact A.R_func a₁ (A.R_trans (hw.ha _ rt) a₃)

theorem resCoverMono_spec (t s : K.P) (k : K.le t q) (k' : K.le s t) (w : Wit K)
    (hw : resCoverW r Y (G := G) t k w) :
    resCoverW r Y (G := G) s (K.trans k' k) (resCoverMono r Y t s k k' w hw) := by
  cases w with
  | leaf => exact hw.elim
  | node z d g => exact resW_mono r Y k' hw

/-- The sieve of the restricted cover. -/
def resSieve : Sieve K q :=
  ⟨fun t k => Nonempty {w : Wit K // resCoverW r Y (G := G) t k w},
    fun t s k k' x => x.elim fun m =>
      ⟨⟨resCoverMono r Y t s k k' m.1 m.2, resCoverMono_spec r Y t s k k' m.1 m.2⟩⟩⟩

theorem resSieve_dense (e : PlusR A r F G) : (resSieve r Y (G := G)).Dense := by
  obtain ⟨S, hS, HS⟩ := e
  refine Sieve.Dense.mono (((Y.D.sieve_dense.res h).and G.C.sieve_dense).and hS) ?_
  rintro t k ⟨⟨⟨md⟩, ⟨mg⟩⟩, ms⟩
  exact ⟨⟨.node t md.1 mg.1, ⟨md.2, mg.2, fun γt rt => HS t k ms _ _ γt rt⟩⟩⟩

/-- The restricted cover. -/
def resCover (e : PlusR A r F G) : Cover K q where
  W := resCoverW r Y
  monoW := resCoverMono r Y
  monoW_spec := resCoverMono_spec r Y
  denseW := resSieve_dense r Y e

/-- The refinement map of the restricted cover. -/
def resπ (e : PlusR A r F G) (t : K.P) (k : K.le t q) : (resCover r Y e).C t k → G.C.C t k
  | ⟨.leaf, hw⟩ => hw.elim
  | ⟨.node _ _ g, hw⟩ => ⟨g, hw.hg⟩

/-- The restricted family. -/
def resY (e : PlusR A r F G) (t : K.P) (k : K.le t q) :
    (m : (resCover r Y e).C t k) → (γt : Γ.V t) → (rt : Γ.R k γ' γt) →
      B.V t ⟨γt, G.x t k (resπ r Y e t k m) γt rt⟩
  | ⟨.leaf, hw⟩, _, _ => hw.elim
  | ⟨.node _ d _, hw⟩, γt, rt =>
    B.res (edge (Γ.R_refl t γt) (hw.ha γt rt)) (Y.y t _ ⟨d, hw.hd⟩ γt (Γ.R_trans r rt))

/-- The restricted family is related to the values of `Y`. -/
theorem resY_R (e : PlusR A r F G) {t : K.P} {k : K.le t q} (m : (resCover r Y e).C t k)
    (mY : Y.D.C t (K.trans k h)) (γt : Γ.V t) (rt : Γ.R k γ' γt)
    (a : A.R (Γ.R_refl t γt) (F.x t (K.trans k h) (Y.π t _ mY) γt (Γ.R_trans r rt))
      (G.x t k (resπ r Y e t k m) γt rt)) :
    B.R (edge (Γ.R_refl t γt) a) (Y.y t _ mY γt (Γ.R_trans r rt)) (resY r Y e t k m γt rt) := by
  obtain ⟨w, hw⟩ := m
  cases w with
  | leaf => exact hw.elim
  | node z d g =>
    exact B.R_trans (Y.c t t _ (K.refl t) mY ⟨d, hw.hd⟩ γt γt (Γ.R_trans r rt) (Γ.R_refl t γt))
      (B.res_R (edge (Γ.R_refl t γt) (hw.ha γt rt)) _)

/-- The restriction of an element along an edge. -/
def PlusDepEl.res (e : PlusR A r F G) : PlusDepEl B G where
  D := resCover r Y e
  π := resπ r Y e
  y := resY r Y e
  c := fun t s k k' m m' γt γs rt rs => by
    obtain ⟨w, hw⟩ := m
    cases w with
    | leaf => exact hw.elim
    | node z d g =>
      let mY : Y.D.C t (K.trans k h) := ⟨d, hw.hd⟩
      let mY' : Y.D.C s (K.trans (K.trans k' k) h) := Y.D.mono t s _ k' mY
      have e₁ := resY_R r Y e ⟨.node z d g, hw⟩ mY γt rt (hw.ha γt rt)
      have a' : A.R (Γ.R_refl s γs)
          (F.x s (K.trans (K.trans k' k) h) (Y.π s _ mY') γs (Γ.R_trans r (Γ.R_trans rt rs)))
          (G.x s (K.trans k' k) (resπ r Y e s _ m') γs (Γ.R_trans rt rs)) :=
        A.R_func (F.c t s _ k' (Y.π t _ mY) (Y.π s _ mY') γt γs (Γ.R_trans r rt) rs)
          (A.R_trans (hw.ha γt rt) (G.c t s k k' _ (resπ r Y e s _ m') γt γs rt rs))
      have e₂ := resY_R r Y e m' mY' γs (Γ.R_trans rt rs) a'
      have e₃ := Y.c t s _ k' mY mY' γt γs (Γ.R_trans r rt) rs
      exact B.R_trans (B.R_symm e₁) (B.R_trans e₃ e₂)

end Res

/-! ## The family -/

variable (B)

/-- The dependent plus construction: a family over `ext Γ (Ty.plus A)`. -/
def Ty.plusDep : Ty (ext Γ (Ty.plus A)) where
  V := fun _ x => PlusDepEl B x.2
  R := fun e Y Z => PlusDepR B e.fst Y Z
  R_refl := fun _ x Y => ⟨Sieve.top _, Sieve.top_dense _,
    fun t k _ mY mZ γt rt _ => Y.c t t k (K.refl t) mY mZ γt γt rt (Γ.R_refl t γt)⟩
  R_symm := fun {_ _ _ r} {_ _} e => by
    obtain ⟨T, hT, H⟩ := e
    exact ⟨T, hT, fun t k m mZ mY γt rt a =>
      B.R_symm (H t k m mY mZ γt (Γ.R_trans (Γ.R_symm r.fst) rt) (A.R_symm a))⟩
  R_trans := fun {_ _ _ _ h' _ _ _ r₁ r₂} {Y Z W} e₁ e₂ => by
    obtain ⟨T₁, hT₁, H₁⟩ := e₁
    obtain ⟨T₂, hT₂, H₂⟩ := e₂
    obtain ⟨S₁, hS₁, HS₁⟩ := r₁.snd
    obtain ⟨S₂, hS₂, HS₂⟩ := r₂.snd
    refine ⟨Sieve.and (Sieve.and (Sieve.and (Sieve.res h' T₁) T₂) (Sieve.res h' Z.D.sieve))
      (Sieve.and (Sieve.res h' S₁) S₂),
      (((hT₁.res h').and hT₂).and (Z.D.sieve_dense.res h')).and ((hS₁.res h').and hS₂), ?_⟩
    intro t k mT mY mW γt rt _
    obtain ⟨⟨⟨m₁, m₂⟩, ⟨mZ⟩⟩, ⟨s₁, s₂⟩⟩ := mT
    have a₁ := HS₁ t (K.trans k h') s₁ (Y.π t _ mY) (Z.π t _ mZ) γt (Γ.R_trans r₂.fst rt)
    have a₂ := HS₂ t k s₂ (Z.π t _ mZ) (W.π t k mW) γt rt
    exact B.R_trans (H₁ t (K.trans k h') m₁ mY mZ γt (Γ.R_trans r₂.fst rt) a₁)
      (H₂ t k m₂ mZ mW γt rt a₂)
  res := fun e Y => PlusDepEl.res e.fst Y e.snd
  res_R := fun e Y => ⟨Sieve.top _, Sieve.top_dense _,
    fun _ _ _ mY m γt rt a => resY_R e.fst Y e.snd m mY γt rt a⟩
  R_func := fun {_ _ h _ _ _ r₁ r₂} {Y Z Z'} e₁ e₂ => by
    obtain ⟨T₁, hT₁, H₁⟩ := e₁
    obtain ⟨T₂, hT₂, H₂⟩ := e₂
    obtain ⟨S₁, hS₁, HS₁⟩ := r₁.snd
    obtain ⟨S₂, hS₂, HS₂⟩ := r₂.snd
    refine ⟨Sieve.and (Sieve.and (Sieve.and T₁ T₂) (Sieve.res h Y.D.sieve)) (Sieve.and S₁ S₂),
      ((hT₁.and hT₂).and (Y.D.sieve_dense.res h)).and (hS₁.and hS₂), ?_⟩
    intro t k mT mZ mZ' γt rt _
    obtain ⟨⟨⟨m₁, m₂⟩, ⟨mY⟩⟩, ⟨s₁, s₂⟩⟩ := mT
    have rt₁ := Γ.R_trans (Γ.R_func r₁.fst r₂.fst) rt
    exact B.R_trans
      (B.R_symm (H₁ t k m₁ mY mZ γt rt₁ (HS₁ t k s₁ (Y.π t _ mY) (Z.π t k mZ) γt rt₁)))
      (H₂ t k m₂ mY mZ' γt rt (HS₂ t k s₂ (Y.π t _ mY) (Z'.π t k mZ') γt rt))

/-! ## Separatedness -/

/-- The sieve of the stages below which two elements over the same family agree. -/
def agreeDepSieve {p : K.P} {γ : Γ.V p} {F : PlusEl A p γ} (Y Z : PlusDepEl B F) : Sieve K p :=
  ⟨fun t k => ∀ s (k' : K.le s t) (mY : Y.D.C s (K.trans k' k)) (mZ : Z.D.C s (K.trans k' k))
      (γs : Γ.V s) (rs : Γ.R (K.trans k' k) γ γs)
      (a : A.R (Γ.R_refl s γs) (F.x s _ (Y.π s _ mY) γs rs) (F.x s _ (Z.π s _ mZ) γs rs)),
      B.R (edge (Γ.R_refl s γs) a) (Y.y s _ mY γs rs) (Z.y s _ mZ γs rs),
    fun _ _ _ k' H s k'' mY mZ γs rs a => H s (K.trans k'' k') mY mZ γs rs a⟩

/-- The dependent plus construction is separated, for every family. -/
theorem Ty.plusDep_separated : (Ty.plusDep B).Separated := by
  intro p x S hS Y Z H
  refine ⟨agreeDepSieve B Y Z, Sieve.Dense.local hS (fun u hu mu => ?_),
    fun t k T mY mZ γt rt a => T t (K.refl t) mY mZ γt rt a⟩
  have e := (ext Γ (Ty.plus A)).res_R hu x
  obtain ⟨Tu, hTu, HTu⟩ := H u hu mu _ e _ _ ((Ty.plusDep B).res_R e Y)
    ((Ty.plusDep B).res_R e Z)
  refine hTu.mono (fun t kt mt => ?_)
  intro s k' mY mZ γs rs a
  have rs' : Γ.R (K.trans k' kt) (Γ.res hu x.1) γs :=
    Ctx.res_edge Γ hu (K.trans k' kt) _ (Γ.res_R hu x.1) rs
  have refl_a : ∀ (m : Y.D.C s (K.trans (K.trans k' kt) hu)) γs' (rs'' : Γ.R (K.trans k' kt)
      (Γ.res hu x.1) γs'), A.R (Γ.R_refl s γs')
      (x.2.x s _ (Y.π s _ m) γs' (Γ.R_trans e.fst rs''))
      (((Ty.plus A).res e.fst x.2).x s (K.trans k' kt) (Y.π s _ m) γs' rs'') :=
    fun m γs' _ => A.R_refl s γs' _
  let wY : (resCover e.fst Y e.snd).C s (K.trans k' kt) :=
    ⟨.node s mY.1 (Y.π s _ mY).1, ⟨mY.2, (Y.π s _ mY).2, fun γs' rs'' => refl_a mY γs' rs''⟩⟩
  let wZ : (resCover e.fst Z e.snd).C s (K.trans k' kt) :=
    ⟨.node s mZ.1 (Z.π s _ mZ).1, ⟨mZ.2, (Z.π s _ mZ).2, fun γs' rs'' => by
      exact A.R_refl s γs' _⟩⟩
  have h1 := resY_R e.fst Y e.snd wY mY γs rs' (refl_a mY γs rs')
  have h2 := resY_R e.fst Z e.snd wZ mZ γs rs' (A.R_refl s γs _)
  have h3 := HTu s (K.trans k' kt) (Tu.2 _ _ _ k' mt) wY wZ γs rs' a
  exact B.R_trans h1 (B.R_trans h3 (B.R_symm h2))

/-! ## The dependent plus construction of a separated family is a sheaf -/

section Bind

variable {p : K.P} (C : Cover K p) (D : ∀ q (h : K.le q p), C.C q h → Cover K q)

/-- Membership in the composite cover through the stage `q` of the outer cover. -/
structure BindW (t q : K.P) (m w : Wit K) : Prop where
  /-- `q` is below `p`. -/
  hq : K.le q p
  /-- `m` witnesses `q` in the outer cover. -/
  hm : C.W q hq m
  /-- `t` is below `q`. -/
  k : K.le t q
  /-- `w` witnesses `t` in the cover at `q`. -/
  hw : (D q hq ⟨m, hm⟩).W t k w

/-- The witness predicate of the composite cover. -/
def bindW (t : K.P) (_ : K.le t p) : Wit K → Prop
  | .leaf => False
  | .node q m w => BindW C D t q m w

/-- The upward map of witnesses of the composite cover. -/
def bindMono (t s : K.P) (ht : K.le t p) (hs : K.le s t) :
    (w : Wit K) → bindW C D t ht w → Wit K
  | .leaf, hw => hw.elim
  | .node q m w, hw => .node q m ((D q hw.hq ⟨m, hw.hm⟩).monoW t s hw.k hs w hw.hw)

theorem bindMono_spec (t s : K.P) (ht : K.le t p) (hs : K.le s t) (w : Wit K)
    (hw : bindW C D t ht w) : bindW C D s (K.trans hs ht) (bindMono C D t s ht hs w hw) := by
  cases w with
  | leaf => exact hw.elim
  | node q m w =>
    exact ⟨hw.hq, hw.hm, K.trans hs hw.k, (D q hw.hq ⟨m, hw.hm⟩).monoW_spec t s hw.k hs w hw.hw⟩

/-- The sieve of the composite cover. -/
def bindSieve : Sieve K p :=
  ⟨fun t ht => Nonempty {w : Wit K // bindW C D t ht w},
    fun t s ht hs x => x.elim fun m =>
      ⟨⟨bindMono C D t s ht hs m.1 m.2, bindMono_spec C D t s ht hs m.1 m.2⟩⟩⟩

theorem bindSieve_dense : (bindSieve C D).Dense := by
  refine Sieve.Dense.local C.sieve_dense (fun q hq mq => ?_)
  obtain ⟨m⟩ := mq
  refine Sieve.Dense.mono (D q hq m).sieve_dense ?_
  intro t kt ⟨w⟩
  exact ⟨⟨.node q m.1 w.1, ⟨hq, m.2, kt, w.2⟩⟩⟩

/-- The composite of a cover and a cover at each of its stages. -/
def Cover.bind : Cover K p where
  W := bindW C D
  monoW := bindMono C D
  monoW_spec := bindMono_spec C D
  denseW := bindSieve_dense C D

end Bind

section GlueDep

variable {p : K.P} {x : (ext Γ (Ty.plus A)).V p} {C : Cover K p} (Φ : Fam (Ty.plusDep B) x C)

/-- The element of the family at the chosen restriction. -/
abbrev canonDep (q : K.P) (h : K.le q p) (m : C.C q h) : PlusDepEl B ((Ty.plus A).res
    (Γ.res_R h x.1) x.2) :=
  Φ q h m ((ext Γ (Ty.plus A)).res h x) ((ext Γ (Ty.plus A)).res_R h x)

/-- The composite cover of the amalgamation. -/
def depCover : Cover K p := Cover.bind C fun q h m => (canonDep B Φ q h m).D

/-- The refinement map of the composite cover. -/
def depπ (t : K.P) (ht : K.le t p) : (depCover B Φ).C t ht → x.2.C.C t ht
  | ⟨.leaf, hw⟩ => hw.elim
  | ⟨.node q m w, hw⟩ => (canonDep B Φ q hw.hq ⟨m, hw.hm⟩).π t hw.k ⟨w, hw.hw⟩

/-- The composite family. -/
def depY (t : K.P) (ht : K.le t p) : (mw : (depCover B Φ).C t ht) → (γt : Γ.V t) →
    (rt : Γ.R ht x.1 γt) → B.V t ⟨γt, x.2.x t ht (depπ B Φ t ht mw) γt rt⟩
  | ⟨.leaf, hw⟩, _, _ => hw.elim
  | ⟨.node q m w, hw⟩, γt, rt =>
    (canonDep B Φ q hw.hq ⟨m, hw.hm⟩).y t hw.k ⟨w, hw.hw⟩ γt
      (Ctx.res_edge Γ hw.hq hw.k ht (Γ.res_R hw.hq x.1) rt)

variable {Φ} (hB : B.Separated) (c : Fam.Compat Φ)
include hB c

/-- Values of the families at two stages of the outer cover are related: through the family at
the lower stage, by separatedness of `B`. -/
theorem plusDep_key {q₁ q₂ t u : K.P} {h₁ : K.le q₁ p} {h₂ : K.le q₂ p} (m₁ : C.C q₁ h₁)
    (m₂ : C.C q₂ h₂) {x₁ : (ext Γ (Ty.plus A)).V q₁} (e₁ : (ext Γ (Ty.plus A)).R h₁ x x₁)
    {x₂ : (ext Γ (Ty.plus A)).V q₂} (e₂ : (ext Γ (Ty.plus A)).R h₂ x x₂)
    {k₁ : K.le t q₁} {k₂ : K.le u q₂} {ku : K.le u t}
    (w₁ : (Φ q₁ h₁ m₁ x₁ e₁).D.C t k₁) (w₂ : (Φ q₂ h₂ m₂ x₂ e₂).D.C u k₂)
    {γt : Γ.V t} (r₁ : Γ.R k₁ x₁.1 γt) {γu : Γ.V u} (r₂ : Γ.R k₂ x₂.1 γu) (eu : Γ.R ku γt γu)
    (a : A.R eu (x₁.2.x t k₁ ((Φ q₁ h₁ m₁ x₁ e₁).π t k₁ w₁) γt r₁)
      (x₂.2.x u k₂ ((Φ q₂ h₂ m₂ x₂ e₂).π u k₂ w₂) γu r₂)) :
    B.R (edge eu a) ((Φ q₁ h₁ m₁ x₁ e₁).y t k₁ w₁ γt r₁)
      ((Φ q₂ h₂ m₂ x₂ e₂).y u k₂ w₂ γu r₂) := by
  have mu : C.C u (K.trans (K.trans ku k₁) h₁) := C.mono q₁ u h₁ (K.trans ku k₁) m₁
  have e₁' := (ext Γ (Ty.plus A)).res_R (K.trans ku k₁) x₁
  have e₂' : (ext Γ (Ty.plus A)).R k₂ x₂ ((ext Γ (Ty.plus A)).res (K.trans ku k₁) x₁) :=
    Ctx.res_edge (ext Γ (Ty.plus A)) h₂ k₂ _ e₂ ((ext Γ (Ty.plus A)).R_trans e₁ e₁')
  obtain ⟨T₁, hT₁, H₁⟩ := c q₁ u h₁ (K.trans ku k₁) m₁ mu x₁ _ e₁ e₁'
  obtain ⟨T₂, hT₂, H₂⟩ := c q₂ u h₂ k₂ m₂ mu x₂ _ e₂ e₂'
  refine hB.R_of (edge eu a) (Sieve.and (Sieve.and T₁ T₂)
    (Φ u _ mu _ ((ext Γ (Ty.plus A)).R_trans e₁ e₁')).D.sieve)
    ((hT₁.and hT₂).and (Cover.sieve_dense _)) ?_
  intro v kv mT γv ev b₁ b₂ hb₁ hb₂
  obtain ⟨⟨t₁, t₂⟩, ⟨mv⟩⟩ := mT
  have w₁v := (Φ q₁ h₁ m₁ x₁ e₁).D.mono t v k₁ (K.trans kv ku) w₁
  have w₂v := (Φ q₂ h₂ m₂ x₂ e₂).D.mono u v k₂ kv w₂
  have rv : Γ.R kv (Γ.res (K.trans ku k₁) x₁.1) γv.1 :=
    Ctx.res_edge Γ (K.trans ku k₁) kv _ (Γ.res_R _ x₁.1) (Γ.R_trans r₁ (Γ.R_trans eu ev.fst))
  have n₁ := (Φ q₁ h₁ m₁ x₁ e₁).c t v k₁ (K.trans kv ku) w₁ w₁v γt γv.1 r₁
    (Γ.R_trans eu ev.fst)
  have n₂ := (Φ q₂ h₂ m₂ x₂ e₂).c u v k₂ kv w₂ w₂v γu γv.1 r₂ ev.fst
  have A1 := x₁.2.c v v _ (K.refl v) ((Φ q₁ h₁ m₁ x₁ e₁).π v _ w₁v)
    ((Φ u _ mu _ ((ext Γ (Ty.plus A)).R_trans e₁ e₁')).π v kv mv) γv.1 γv.1
    (Γ.R_trans e₁'.fst rv) (Γ.R_refl v γv.1)
  have c₂ := x₂.2.c u v k₂ kv ((Φ q₂ h₂ m₂ x₂ e₂).π u k₂ w₂) ((Φ q₂ h₂ m₂ x₂ e₂).π v _ w₂v)
    γu γv.1 r₂ ev.fst
  have c₁ := x₁.2.c t v k₁ (K.trans kv ku) ((Φ q₁ h₁ m₁ x₁ e₁).π t k₁ w₁)
    ((Φ q₁ h₁ m₁ x₁ e₁).π v _ w₁v) γt γv.1 r₁ (Γ.R_trans eu ev.fst)
  have A2 := A.R_trans (A.R_func (A.R_trans a c₂) c₁) A1
  have a₁ := H₁ v kv t₁ w₁v mv γv.1 rv A1
  have a₂ := H₂ v kv t₂ w₂v mv γv.1 rv A2
  exact B.R_trans (B.R_trans (B.R_func hb₁ n₁) a₁)
    (B.R_trans (B.R_symm a₂) (B.R_func n₂ hb₂))

theorem depY_compat (t s : K.P) (k : K.le t p) (k' : K.le s t) (m : (depCover B Φ).C t k)
    (m' : (depCover B Φ).C s (K.trans k' k)) (γt : Γ.V t) (γs : Γ.V s) (rt : Γ.R k x.1 γt)
    (rs : Γ.R k' γt γs) :
    B.R (edge rs (x.2.c t s k k' (depπ B Φ t k m) (depπ B Φ s _ m') γt γs rt rs))
      (depY B Φ t k m γt rt) (depY B Φ s (K.trans k' k) m' γs (Γ.R_trans rt rs)) := by
  obtain ⟨w₁, hw₁⟩ := m
  obtain ⟨w₂, hw₂⟩ := m'
  cases w₁ with
  | leaf => exact hw₁.elim
  | node q₁ m₁ w₁ =>
    cases w₂ with
    | leaf => exact hw₂.elim
    | node q₂ m₂ w₂ =>
      exact plusDep_key B hB c ⟨m₁, hw₁.hm⟩ ⟨m₂, hw₂.hm⟩ _ _ ⟨w₁, hw₁.hw⟩ ⟨w₂, hw₂.hw⟩ _ _ rs
        (x.2.c t s k k' (depπ B Φ t k ⟨_, hw₁⟩) (depπ B Φ s _ ⟨_, hw₂⟩) γt γs rt rs)

end GlueDep

/-- The dependent plus construction of a separated family is a sheaf. -/
def Ty.IsSheaf.plusDep (hB : B.Separated) : (Ty.plusDep B).IsSheaf where
  separated := Ty.plusDep_separated B
  glue := fun _ _ C Φ c => ⟨depCover B Φ, depπ B Φ, depY B Φ, depY_compat B hB c⟩
  glue_amalg := by
    intro p x C Φ c q h m x' e
    refine ⟨Sieve.top _, Sieve.top_dense _, ?_⟩
    intro t k _ mY mZ γt rt a
    obtain ⟨w₁, hw₁⟩ := mY
    cases w₁ with
    | leaf => exact hw₁.elim
    | node q₁ m₁ w₁ =>
      exact plusDep_key B hB c ⟨m₁, hw₁.hm⟩ m _ e ⟨w₁, hw₁.hw⟩ mZ _ rt (Γ.R_refl t γt) a

/-! ## The counit on units: the dependent plus construction of a sheaf family -/

section Eta

variable {B} (hB : B.IsSheaf) (a : Tm Γ A)

/-- An element over the unit of `a`, as a family of `B` at `⟨γ, a⟩`. -/
def etaFam {p : K.P} {γ : Γ.V p} (Y : PlusDepEl B (plusUnit A (a.V p γ))) :
    Fam B (Γ := ext Γ A) ⟨γ, a.V p γ⟩ Y.D :=
  fun t k m x' e => B.res (edge (Γ.R_refl t x'.1) (A.R_func (A.res_R e.fst (a.V p γ)) e.snd))
    (Y.y t k m x'.1 e.fst)

theorem etaFam_compat {p : K.P} {γ : Γ.V p} (Y : PlusDepEl B (plusUnit A (a.V p γ))) :
    Fam.Compat (etaFam a Y) :=
  fun t s k k' m m' x' x'' e e' =>
    B.R_trans (B.R_symm (B.res_R _ _))
      (B.R_trans (Y.c t s k k' m m' x'.1 x''.1 e.fst e'.fst) (B.res_R _ _))

/-- The family of restrictions of an element of `B` at `⟨γ, a⟩`, over the maximal cover. -/
def etaInv {p : K.P} {γ : Γ.V p} (b : B.V p ⟨γ, a.V p γ⟩) :
    PlusDepEl B (plusUnit A (a.V p γ)) where
  D := Cover.top p
  π := fun _ _ m => m
  y := fun _ _ _ _ rt => B.res (edge rt (A.res_R rt (a.V p γ))) b
  c := fun _ _ _ _ _ _ _ _ _ rs =>
    B.R_div (edge rs (A.R_div rs (A.res_R _ (a.V p γ)) (A.res_R _ (a.V p γ)))) (B.res_R _ b)
      (B.res_R _ b)

/-- The dependent plus construction of a sheaf family, at the unit of a term, is the family at
the term. -/
def Ty.plusDepEtaIso :
    Ty.Iso ((Ty.plusDep B).sub (inst (Tm.plusEta a))) (B.sub (inst a)) where
  to := fun p γ Y => hB.glue p ⟨γ, a.V p γ⟩ Y.D (etaFam a Y) (etaFam_compat a Y)
  inv := fun _ _ b => etaInv a b
  to_R := fun {p q h γ γ'} r {Y Z} e => by
    obtain ⟨T, hT, H⟩ := e
    refine hB.separated.R_of (edge r (a.R r)) (Sieve.and (Sieve.and T Z.D.sieve)
      (Sieve.res h Y.D.sieve)) ((hT.and Z.D.sieve_dense).and (Y.D.sieve_dense.res h)) ?_
    intro v kv mT xv ev b₁ b₂ hb₁ hb₂
    obtain ⟨⟨tv, ⟨mZ⟩⟩, ⟨mY⟩⟩ := mT
    have g₁ := hB.glue_amalg p ⟨γ, a.V p γ⟩ Y.D (etaFam a Y) (etaFam_compat a Y) v _ mY xv
      ((ext Γ A).R_trans (edge r (a.R r)) ev)
    have g₂ := hB.glue_amalg q ⟨γ', a.V q γ'⟩ Z.D (etaFam a Z) (etaFam_compat a Z) v kv mZ xv ev
    have aa : A.R (Γ.R_refl v xv.1) (A.res (Γ.R_trans r ev.fst) (a.V p γ))
        (A.res ev.fst (a.V q γ')) :=
      A.R_func (A.res_R _ _) (A.R_trans (a.R r) (A.res_R _ _))
    have hv := H v kv tv mY mZ xv.1 ev.fst aa
    exact B.R_trans (B.R_trans (B.R_func hb₁ g₁) (B.R_trans (B.R_symm (B.res_R _ _))
      (B.R_trans hv (B.res_R _ _)))) (B.R_func g₂ hb₂)
  inv_R := fun r _ _ e => ⟨Sieve.top _, Sieve.top_dense _, fun _ _ _ _ _ _ _ _ =>
    B.R_func (B.res_R _ _) (B.R_trans e (B.res_R _ _))⟩
  inv_to := fun p γ Y => ⟨Sieve.top _, Sieve.top_dense _, fun t k _ _ mY γt rt _ =>
    B.R_trans (B.R_func (B.res_R _ _)
      (hB.glue_amalg p ⟨γ, a.V p γ⟩ Y.D (etaFam a Y) (etaFam_compat a Y) t k mY
        ⟨γt, A.res rt (a.V p γ)⟩ (edge rt (A.res_R rt _))))
      (B.R_symm (B.res_R _ _))⟩
  to_inv := fun p γ b => B.R_symm (hB.amalg_unique (etaFam a (etaInv a b))
    (etaFam_compat a (etaInv a b)) fun _ _ _ _ _ => B.R_trans (B.res_R _ _) (B.res_R _ _))

end Eta

/-! ## Dependent sums -/

variable {B}

variable (B)

/-- The sheafification of a family over the sheafification of its base. -/
def Ty.sheafDep : Ty (ext Γ (Ty.sheafify A)) := Ty.plusDep (Ty.plusDep B)

/-- The sheafification of a family is a sheaf. -/
def Ty.IsSheaf.sheafDep : (Ty.sheafDep B).IsSheaf :=
  Ty.IsSheaf.plusDep (Ty.plusDep B) (Ty.plusDep_separated B)

variable {B}

end Sheaf
