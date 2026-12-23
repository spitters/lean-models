/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Classifier

/-!
# The plus construction

The elements of `Ty.plus A` are the compatible families of `A` over a cover (`PlusEl`); two of them are related when their
values agree on a dense sieve (`PlusR`). The quotient of the classical construction is here the equality of the setoid.

* `Ty.plus_separated`: `Ty.plus A` is separated.
* `Ty.IsSheaf.plus`: if `A` is separated, `Ty.plus A` is a sheaf. The amalgamation of a family of families is the family over
  the composite cover, whose witnesses record the stage of the outer cover.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid)

variable {K : BasePreorder.{u}} [Topology K]

variable {Γ : Ctx K}

/-! ## The type of compatible families -/

/-- A compatible family over a dense cover. -/
structure PlusEl (A : Ty Γ) (p : K.P) (γ : Γ.V p) : Type u where
  /-- The cover. -/
  C : Cover K p
  /-- The family. -/
  x : Fam A γ C
  /-- It is compatible. -/
  c : Fam.Compat x

/-- Agreement on a dense sieve, along an edge. -/
def PlusR (A : Ty Γ) {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
    (F : PlusEl A p γ) (G : PlusEl A q γ') : Prop :=
  ∃ T : Sieve K q, T.Dense ∧ ∀ t (k : K.le t q), T.1 t k → ∀ (mF : F.C.C t (K.trans k h))
    (mG : G.C.C t k) (γt : Γ.V t) (rt : Γ.R k γ' γt),
    A.R (Γ.R_refl t γt) (F.x t (K.trans k h) mF γt (Γ.R_trans r rt)) (G.x t k mG γt rt)

variable {A : Ty Γ}

/-- The restriction of a family. -/
def PlusEl.res {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
    (F : PlusEl A p γ) : PlusEl A q γ' where
  C := Cover.res h F.C
  x := fun t k m γt rt => F.x t (K.trans k h) m γt (Γ.R_trans r rt)
  c := fun t u k k' m m' γt γu rt rt' => F.c t u (K.trans k h) k' m m' γt γu (Γ.R_trans r rt) rt'

/-- The plus construction. -/
def Ty.plus (A : Ty Γ) : Ty Γ where
  V := PlusEl A
  R := fun r F G => PlusR A r F G
  R_refl := fun _ γ F => ⟨Sieve.top _, Sieve.top_dense _,
    fun t k _ mF mG γt rt => F.c t t k (K.refl t) mF mG γt γt rt (Γ.R_refl t γt)⟩
  R_symm := fun {_ _ _ r} {_ _} e => by
    obtain ⟨T, hT, H⟩ := e
    exact ⟨T, hT, fun t k m mG mF γt rt =>
      A.R_symm (H t k m mF mG γt (Γ.R_trans (Γ.R_symm r) rt))⟩
  R_trans := fun {_ _ _ _ h' _ _ _ r₁ r₂} {_ G _} e₁ e₂ => by
    obtain ⟨T₁, hT₁, H₁⟩ := e₁
    obtain ⟨T₂, hT₂, H₂⟩ := e₂
    refine ⟨Sieve.and (Sieve.and (Sieve.res h' T₁) T₂) (Sieve.res h' G.C.sieve),
      ((hT₁.res h').and hT₂).and (G.C.sieve_dense.res h'), ?_⟩
    intro t k mT mF mH γt rt
    obtain ⟨⟨m₁, m₂⟩, ⟨mG⟩⟩ := mT
    exact A.R_trans (H₁ t (K.trans k h') m₁ mF mG γt (Γ.R_trans r₂ rt)) (H₂ t k m₂ mG mH γt rt)
  res := fun r F => PlusEl.res r F
  res_R := fun {_ _ h _ _} r F => ⟨Sieve.top _, Sieve.top_dense _,
    fun t k _ mF mG γt rt =>
      F.c t t (K.trans k h) (K.refl t) mF mG γt γt (Γ.R_trans r rt) (Γ.R_refl t γt)⟩
  R_func := fun {_ _ h _ _ _ r₁ r₂} {F _ _} e₁ e₂ => by
    obtain ⟨T₁, hT₁, H₁⟩ := e₁
    obtain ⟨T₂, hT₂, H₂⟩ := e₂
    refine ⟨Sieve.and (Sieve.and T₁ T₂) (Sieve.res h F.C.sieve),
      (hT₁.and hT₂).and (F.C.sieve_dense.res h), ?_⟩
    intro t k mT mG mG' γt rt
    obtain ⟨⟨m₁, m₂⟩, ⟨mF⟩⟩ := mT
    exact A.R_trans (A.R_symm (H₁ t k m₁ mF mG γt (Γ.R_trans (Γ.R_func r₁ r₂) rt)))
      (H₂ t k m₂ mF mG' γt rt)

/-! ## The unit -/

/-- The family of restrictions of an element, over the maximal cover. -/
def plusUnit (A : Ty Γ) {p : K.P} {γ : Γ.V p} (a : A.V p γ) : PlusEl A p γ :=
  ⟨Cover.top p, Fam.ofElem A _ a, Fam.ofElem_compat A _ a⟩

theorem plusUnit_R {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} {r : Γ.R h γ γ'}
    {a : A.V p γ} {b : A.V q γ'} (e : A.R r a b) : PlusR A r (plusUnit A a) (plusUnit A b) :=
  ⟨Sieve.top _, Sieve.top_dense _, fun _ _ _ _ _ _ rt =>
    A.R_func (A.res_R (Γ.R_trans r rt) a) (A.R_trans e (A.res_R rt b))⟩

/-- The unit as a map of terms. -/
def Tm.plusEta (a : Tm Γ A) : Tm Γ (Ty.plus A) where
  V := fun p γ => plusUnit A (a.V p γ)
  R := fun r => plusUnit_R (a.R r)

/-- The unit on the last variable. -/
def liftEta (A : Ty Γ) : Hom (ext Γ A) (ext Γ (Ty.plus A)) where
  map := fun _ x => ⟨x.1, plusUnit A x.2⟩
  rel := fun e => ⟨e.fst, plusUnit_R e.snd⟩

/-- A family restricts, at a stage of its cover, to the unit of its value there. -/
theorem plusR_eta_of_mem {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q}
    (r : Γ.R h γ γ') (F : PlusEl A p γ) (m : F.C.C q h) :
    PlusR A r F (plusUnit A (F.x q h m γ' r)) :=
  ⟨Sieve.top _, Sieve.top_dense _, fun t k _ mF _ γt rt =>
    A.R_func (F.c q t h k m mF γ' γt r rt) (A.res_R rt _)⟩

/-! ## Separatedness -/

/-- The sieve of the stages below which two families agree. -/
def agreeSieve {p : K.P} {γ : Γ.V p} (F G : PlusEl A p γ) : Sieve K p :=
  ⟨fun t ht => ∀ s (k : K.le s t) (mF : F.C.C s (K.trans k ht)) (mG : G.C.C s (K.trans k ht))
      (γs : Γ.V s) (rs : Γ.R (K.trans k ht) γ γs),
      A.R (Γ.R_refl s γs) (F.x s _ mF γs rs) (G.x s _ mG γs rs),
    fun _ _ _ h' H s k mF mG γs rs => H s (K.trans k h') mF mG γs rs⟩

/-- The plus construction is separated. -/
theorem Ty.plus_separated : (Ty.plus A).Separated := by
  intro p γ S hS F G H
  refine ⟨agreeSieve F G, Sieve.Dense.local hS (fun u hu mu => ?_),
    fun t k T mF mG γt rt => T t (K.refl t) mF mG γt rt⟩
  obtain ⟨Tu, hTu, HTu⟩ := H u hu mu (Γ.res hu γ) (Γ.res_R hu γ)
    ((Ty.plus A).res (Γ.res_R hu γ) F) ((Ty.plus A).res (Γ.res_R hu γ) G)
    ((Ty.plus A).res_R _ F) ((Ty.plus A).res_R _ G)
  refine hTu.mono (fun t kt mt => ?_)
  intro v kv mF mG γv rv
  exact HTu v (K.trans kv kt) (Tu.2 _ _ _ kv mt) mF mG γv
    (Ctx.res_edge Γ hu (K.trans kv kt) _ (Γ.res_R hu γ) rv)

/-! ## The plus construction of a separated type is a sheaf -/

section Glue

variable {p : K.P} {γ : Γ.V p} {C : Cover K p} (Φ : Fam (Ty.plus A) γ C)

/-- Membership of `t` in the composite cover through the stage `q` of the outer cover. -/
structure PlusW (t : K.P) (q : K.P) (m : Wit K) (w : Wit K) : Prop where
  /-- `q` is below `p`. -/
  hq : K.le q p
  /-- `m` witnesses `q` in the outer cover. -/
  hm : C.W q hq m
  /-- `t` is below `q`. -/
  k : K.le t q
  /-- `w` witnesses `t` in the cover of the family at `q`. -/
  hw : (Φ q hq ⟨m, hm⟩ (Γ.res hq γ) (Γ.res_R hq γ)).C.W t k w

/-- The witness predicate of the composite cover. -/
def plusCoverW (t : K.P) (_ : K.le t p) : Wit K → Prop
  | .leaf => False
  | .node q m w => PlusW Φ t q m w

/-- The upward map of witnesses of the composite cover. -/
def plusCoverMono (t s : K.P) (ht : K.le t p) (hs : K.le s t) :
    (w : Wit K) → plusCoverW Φ t ht w → Wit K
  | .leaf, hw => hw.elim
  | .node q m w, hw => .node q m
      ((Φ q hw.hq ⟨m, hw.hm⟩ (Γ.res hw.hq γ) (Γ.res_R hw.hq γ)).C.monoW t s hw.k hs w hw.hw)

/-- The composite cover. -/
def plusCover : Cover K p where
  W := plusCoverW Φ
  monoW := plusCoverMono Φ
  monoW_spec := fun t s ht hs w hw => by
    cases w with
    | leaf => exact hw.elim
    | node q m w =>
      exact ⟨hw.hq, hw.hm, K.trans hs hw.k,
        (Φ q hw.hq ⟨m, hw.hm⟩ (Γ.res hw.hq γ) (Γ.res_R hw.hq γ)).C.monoW_spec t s hw.k hs w hw.hw⟩
  denseW := by
    refine Sieve.Dense.local C.sieve_dense (fun q hq mq => ?_)
    obtain ⟨m⟩ := mq
    refine Sieve.Dense.mono (Φ q hq m (Γ.res hq γ) (Γ.res_R hq γ)).C.sieve_dense ?_
    intro t kt ⟨w⟩
    exact ⟨⟨.node q m.1 w.1, ⟨hq, m.2, kt, w.2⟩⟩⟩

/-- The composite family. -/
def plusFam : Fam A γ (plusCover Φ) := fun t ht mw γt rt =>
  match mw with
  | ⟨.leaf, hw⟩ => hw.elim
  | ⟨.node q m w, hw⟩ =>
    (Φ q hw.hq ⟨m, hw.hm⟩ (Γ.res hw.hq γ) (Γ.res_R hw.hq γ)).x t hw.k ⟨w, hw.hw⟩ γt
      (Ctx.res_edge Γ hw.hq hw.k ht (Γ.res_R hw.hq γ) rt)

variable {Φ} (hA : A.Separated) (c : Fam.Compat Φ)
include hA c

/-- Values of the families at two stages of the outer cover are related: through the family at
the lower stage, by separatedness of `A`. -/
theorem plus_key {q₁ q₂ t u : K.P} {h₁ : K.le q₁ p} {h₂ : K.le q₂ p} (m₁ : C.C q₁ h₁)
    (m₂ : C.C q₂ h₂) {γ₁ : Γ.V q₁} (r₁ : Γ.R h₁ γ γ₁) {γ₂ : Γ.V q₂} (r₂ : Γ.R h₂ γ γ₂)
    {k₁ : K.le t q₁} {k₂ : K.le u q₂} {ku : K.le u t}
    (w₁ : (Φ q₁ h₁ m₁ γ₁ r₁).C.C t k₁) (w₂ : (Φ q₂ h₂ m₂ γ₂ r₂).C.C u k₂)
    {γt : Γ.V t} (e₁ : Γ.R k₁ γ₁ γt) {γu : Γ.V u} (e₂ : Γ.R k₂ γ₂ γu) (eu : Γ.R ku γt γu) :
    A.R eu ((Φ q₁ h₁ m₁ γ₁ r₁).x t k₁ w₁ γt e₁) ((Φ q₂ h₂ m₂ γ₂ r₂).x u k₂ w₂ γu e₂) := by
  have mu : C.C u (K.trans (K.trans ku k₁) h₁) := C.mono q₁ u h₁ (K.trans ku k₁) m₁
  obtain ⟨T₁, hT₁, H₁⟩ := c q₁ u h₁ (K.trans ku k₁) m₁ mu γ₁ γu r₁ (Γ.R_trans e₁ eu)
  obtain ⟨T₂, hT₂, H₂⟩ := c q₂ u h₂ k₂ m₂ mu γ₂ γu r₂ e₂
  refine hA.R_of eu (Sieve.and (Sieve.and T₁ T₂)
    (Φ u _ mu γu (Γ.R_trans r₁ (Γ.R_trans e₁ eu))).C.sieve)
    ((hT₁.and hT₂).and (Cover.sieve_dense _)) ?_
  intro v kv mT γv ev b₁ b₂ hb₁ hb₂
  obtain ⟨⟨t₁, t₂⟩, ⟨mv⟩⟩ := mT
  have w₁v := (Φ q₁ h₁ m₁ γ₁ r₁).C.mono t v k₁ (K.trans kv ku) w₁
  have w₂v := (Φ q₂ h₂ m₂ γ₂ r₂).C.mono u v k₂ kv w₂
  have n₁ := (Φ q₁ h₁ m₁ γ₁ r₁).c t v k₁ (K.trans kv ku) w₁ w₁v γt γv e₁ (Γ.R_trans eu ev)
  have n₂ := (Φ q₂ h₂ m₂ γ₂ r₂).c u v k₂ kv w₂ w₂v γu γv e₂ ev
  have a₁ := H₁ v kv t₁ w₁v mv γv ev
  have a₂ := H₂ v kv t₂ w₂v mv γv ev
  exact A.R_trans (A.R_trans (A.R_trans (A.R_func hb₁ n₁) a₁) (A.R_symm a₂)) (A.R_func n₂ hb₂)

theorem plusFam_compat : Fam.Compat (plusFam Φ) := by
  intro t u ht h' mt mu γt γu rt rt'
  obtain ⟨w₁, hw₁⟩ := mt
  obtain ⟨w₂, hw₂⟩ := mu
  cases w₁ with
  | leaf => exact hw₁.elim
  | node q₁ m₁ w₁ =>
    cases w₂ with
    | leaf => exact hw₂.elim
    | node q₂ m₂ w₂ =>
      exact plus_key hA c ⟨m₁, hw₁.hm⟩ ⟨m₂, hw₂.hm⟩ _ _ ⟨w₁, hw₁.hw⟩ ⟨w₂, hw₂.hw⟩ _ _ rt'

end Glue

/-- The plus construction of a separated type is a sheaf. -/
def Ty.IsSheaf.plus (hA : A.Separated) : (Ty.plus A).IsSheaf where
  separated := Ty.plus_separated
  glue := fun _ _ _ Φ c => ⟨plusCover Φ, plusFam Φ, plusFam_compat hA c⟩
  glue_amalg := by
    intro p γ C Φ c q h m γ' r
    refine ⟨Sieve.top _, Sieve.top_dense _, ?_⟩
    intro t k _ mF mG γt rt
    obtain ⟨w₁, hw₁⟩ := mF
    cases w₁ with
    | leaf => exact hw₁.elim
    | node q₁ m₁ w₁ =>
      exact plus_key hA c ⟨m₁, hw₁.hm⟩ m _ r ⟨w₁, hw₁.hw⟩ mG _ rt (Γ.R_refl t γt)

end Sheaf
