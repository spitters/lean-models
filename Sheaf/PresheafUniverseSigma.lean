/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.PresheafUniverse

/-!
# The universe of presheaves is closed under dependent sums

The code `Tm.codeSigma a b` has at `(p, γ)` and `q ≤ p` the `sigma` code of the code of `a` at the restriction of `γ` to `q`
and of the codes of `b` at its elements. Its restriction functions restrict both components, by `Tm.rawRes`: the restriction
function of a presheaf of codes followed by the cast, on the carriers.

* `Tm.rawRes_rel`, `Tm.rawRes_self`, `Tm.rawRes_trans`: `Tm.rawRes` respects the relations, is the identity along identity
  edges and composes, up to the relations.
* `ElCode.codeSigmaIso`: the decoding of `Tm.codeSigma a b` is isomorphic to the dependent sum of the decodings.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid CodedSetoid CodedSetoid.carrier CodedSetoid.code)
open Sheaf.Code

variable {K : BasePreorder.{u + 1}} {Γ : Ctx K}

section RawRes

variable (T : Tm Γ (Ty.U Γ))

/-- The restriction of a term of the universe on the carriers of its codes, along an edge. -/
noncomputable def Tm.rawRes {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q}
    (r : Γ.R h γ γ') (x : (T.cd p γ).carrier) : (T.cd q γ').carrier :=
  coe _ _ (T.cd_eq r) (T.rho h γ x)

/-- The raw restriction relates to the restriction function. -/
theorem Tm.rawRes_R {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
    {x : (T.cd p γ).carrier} (hx : CodeRel (T.cd p γ) (T.cd p γ) x x) :
    CodeRel ((T.V p γ).c q h) (T.cd q γ') (T.rho h γ x) (T.rawRes r x) :=
  coe_rel _ _ (T.cd_eq r) ((T.V p γ).ρ_rel p q (K.refl p) h hx)

/-- Raw restriction respects the heterogeneous relation of the codes at two related elements of
the context. -/
theorem Tm.rawRes_rel {p q : K.P} {h : K.le q p} {γ₁ γ₂ : Γ.V p} {γ₁' γ₂' : Γ.V q}
    (r₁ : Γ.R h γ₁ γ₁') (r₂ : Γ.R h γ₂ γ₂') (e : Γ.R (K.refl p) γ₁ γ₂)
    {x : (T.cd p γ₁).carrier} {y : (T.cd p γ₂).carrier} (H : CodeRel (T.cd p γ₁) (T.cd p γ₂) x y) :
    CodeRel (T.cd q γ₁') (T.cd q γ₂') (T.rawRes r₁ x) (T.rawRes r₂ y) := by
  have eC := (T.R e).1 q h
  have H' := (T.R e).2 p q (K.refl p) h x y H
  have E₁ := T.cd_eq r₁
  have E₂ := T.cd_eq r₂
  have hx : CodeRel (T.cd p γ₁) (T.cd p γ₁) x x := rel_left ((T.R e).1 p (K.refl p)) H
  have hy : CodeRel (T.cd p γ₂) (T.cd p γ₂) y y := rel_right ((T.R e).1 p (K.refl p)) H
  have c₁ := T.rawRes_R r₁ hx
  have c₂ := T.rawRes_R r₂ hy
  exact rel_trans (eq_symm E₁) (eq_trans eC E₂) (rel_symm E₁ c₁) (rel_trans eC E₂ H' c₂)

/-- Raw restriction along an edge over the identity arrow relates an element to its
restriction. -/
theorem Tm.rawRes_self {p : K.P} {γ γ' : Γ.V p} (r : Γ.R (K.refl p) γ γ')
    {x : (T.cd p γ).carrier} (hx : CodeRel (T.cd p γ) (T.cd p γ) x x) :
    CodeRel (T.cd p γ) (T.cd p γ') x (T.rawRes r x) :=
  rel_trans (T.cd p γ).2.2 (T.cd_eq r)
    (rel_symm (T.cd p γ).2.2 ((T.V p γ).ρ_refl p (K.refl p) hx)) (T.rawRes_R r hx)

/-- Raw restriction of an element is an element. -/
theorem Tm.rawRes_dom {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
    {x : (T.cd p γ).carrier} (hx : CodeRel (T.cd p γ) (T.cd p γ) x x) :
    CodeRel (T.cd q γ') (T.cd q γ') (T.rawRes r x) (T.rawRes r x) :=
  rel_right (T.cd_eq r) (T.rawRes_R r hx)

/-- Raw restriction composes up to the relation. -/
theorem Tm.rawRes_trans {p q s : K.P} {h : K.le q p} {h' : K.le s q} {γ₁ : Γ.V p}
    {γ₂ : Γ.V q} {γ₃ γ₃' : Γ.V s} (r₁ : Γ.R h γ₁ γ₂) (r₂ : Γ.R h' γ₂ γ₃)
    (r₃ : Γ.R (K.trans h' h) γ₁ γ₃')
    {x : (T.cd p γ₁).carrier} (hx : CodeRel (T.cd p γ₁) (T.cd p γ₁) x x) :
    CodeRel (T.cd s γ₃) (T.cd s γ₃') (T.rawRes r₂ (T.rawRes r₁ x)) (T.rawRes r₃ x) := by
  let X : (ElCode T).V p γ₁ := ⟨⟨x, hx⟩⟩
  have a₁ := (ElCode T).res_R r₁ X
  have a₂ := (ElCode T).res_R r₂ ((ElCode T).res r₁ X)
  have a₃ := (ElCode T).res_R r₃ X
  have f := (ElCode T).R_func (r₁ := Γ.R_trans r₁ r₂) (r₂ := r₃) ((ElCode T).R_trans a₁ a₂) a₃
  exact rel_trans (T.cd s γ₃).2.2 (T.cd_eq (Γ.R_func (Γ.R_trans r₁ r₂) r₃))
    (rel_symm (T.cd s γ₃).2.2 ((T.V s γ₃).ρ_refl s (K.refl s)
      (T.rawRes_dom r₂ (T.rawRes_dom r₁ hx)))) f

/-- Over an edge above the identity arrow, the relation of a decoding is the relation of the
codes. -/
theorem ElCode.R_of_rel {p : K.P} {γ₁ γ₂ : Γ.V p} (r : Γ.R (K.refl p) γ₁ γ₂)
    {x : (ElCode T).V p γ₁} {y : (ElCode T).V p γ₂}
    (H : CodeRel (T.cd p γ₁) (T.cd p γ₂) x.down.1 y.down.1) : (ElCode T).R r x y :=
  rel_trans (T.cd p γ₁).2.2 (T.cd_eq r) ((T.V p γ₁).ρ_refl p (K.refl p) x.down.2) H

/-- Conversely. -/
theorem ElCode.rel_of_R {p : K.P} {γ₁ γ₂ : Γ.V p} (r : Γ.R (K.refl p) γ₁ γ₂)
    {x : (ElCode T).V p γ₁} {y : (ElCode T).V p γ₂} (H : (ElCode T).R r x y) :
    CodeRel (T.cd p γ₁) (T.cd p γ₂) x.down.1 y.down.1 :=
  rel_trans (T.cd p γ₁).2.2 (T.cd_eq r)
    (rel_symm (T.cd p γ₁).2.2 ((T.V p γ₁).ρ_refl p (K.refl p) x.down.2)) H

/-- A relation of a decoding along an edge from the raw restriction along a parallel edge. -/
theorem ElCode.R_of_rawRes {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' γ'' : Γ.V q}
    (r : Γ.R h γ γ') (r' : Γ.R h γ γ'') {x : (ElCode T).V p γ} {y : (ElCode T).V q γ'}
    (H : CodeRel (T.cd q γ'') (T.cd q γ') (T.rawRes r' x.down.1) y.down.1) : (ElCode T).R r x y :=
  rel_trans (T.cd_eq r') ((T.R (Γ.R_func r' r)).1 q (K.refl q)) (T.rawRes_R r' x.down.2) H

/-- Conversely. -/
theorem ElCode.rawRes_of_R {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' γ'' : Γ.V q}
    (r : Γ.R h γ γ') (r' : Γ.R h γ γ'') {x : (ElCode T).V p γ} {y : (ElCode T).V q γ'}
    (H : (ElCode T).R r x y) : CodeRel (T.cd q γ'') (T.cd q γ') (T.rawRes r' x.down.1) y.down.1 :=
  rel_trans (eq_symm (T.cd_eq r')) (T.cd_eq r)
    (rel_symm (T.cd_eq r') (T.rawRes_R r' x.down.2)) H

end RawRes

/-- The edge between the chosen restriction of `γ` along `h` and along `h' ∘ h`, over `h'`. -/
theorem resEdge {p q s : K.P} (h : K.le q p) (h' : K.le s q) (γ : Γ.V p) :
    Γ.R h' (Γ.res h γ) (Γ.res (K.trans h' h) γ) :=
  Γ.R_trans (Γ.res_R h' (Γ.res h γ))
    (Γ.R_func (Γ.R_trans (Γ.res_R h γ) (Γ.res_R h' (Γ.res h γ))) (Γ.res_R (K.trans h' h) γ))

section Sigma

variable (a : Tm Γ (Ty.U Γ)) (b : Tm (ext Γ (ElCode a)) (Ty.U (ext Γ (ElCode a))))

/-- The elements of the code of `a` at a stage and an element of the context. -/
abbrev Tm.dom (a : Tm Γ (Ty.U Γ)) {q : K.P} (γ : Γ.V q) (x : (a.cd q γ).carrier) : Prop :=
  CodeRel (a.cd q γ) (a.cd q γ) x x

/-- The `sigma` code at a stage and an element of the context. -/
noncomputable def sigmaCode {q : K.P} (γ : Γ.V q) : CodedSetoid.{u} :=
  ⟨_, ⟨Code.sigma (a.dom γ) (a.cd q γ).code (fun x d => (b.cd q ⟨γ, ⟨⟨x, d⟩⟩⟩).code),
    ⟨(a.cd q γ).2.2, fun _ => Iff.rfl, fun _ => Iff.rfl,
      fun _ _ d d' r =>
        (b.R (edge (A := ElCode a) (a := ⟨⟨_, d⟩⟩) (a' := ⟨⟨_, d'⟩⟩) (Γ.R_refl q γ)
          (ElCode.R_of_rel a (Γ.R_refl q γ) r))).1 q (K.refl q),
      fun x d => ⟨x, d, d⟩, fun x d => ⟨x, d, d⟩⟩⟩⟩

/-- Equal `sigma` codes at elements of the context related over an identity arrow. -/
theorem sigmaCode_eq {q : K.P} {γ₁ γ₂ : Γ.V q} (e : Γ.R (K.refl q) γ₁ γ₂) :
    CodeEq (sigmaCode a b γ₁) (sigmaCode a b γ₂) :=
  ⟨(a.R e).1 q (K.refl q), fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun _ _ d d' r =>
      (b.R (edge (A := ElCode a) (a := ⟨⟨_, d⟩⟩) (a' := ⟨⟨_, d'⟩⟩) e
        (ElCode.R_of_rel a e r))).1 q (K.refl q),
    fun x d => ⟨a.rawRes e x, a.rawRes_dom e d, a.rawRes_self e d⟩,
    fun x' d' => ⟨a.rawRes (Γ.R_symm e) x', a.rawRes_dom _ d',
      rel_symm (eq_symm ((a.R e).1 q (K.refl q))) (a.rawRes_self (Γ.R_symm e) d')⟩⟩

/-- The edge of the extension from the first component of an element of a `sigma` code to its
raw restriction. -/
theorem sigmaEdge {p q : K.P} {h : K.le q p} {γ₁ : Γ.V p} {γ₂ : Γ.V q}
    (r : Γ.R h γ₁ γ₂) (X : (sigmaCode a b γ₁).carrier) :
    (ext Γ (ElCode a)).R h ⟨γ₁, ⟨⟨X.1, X.2.1.down⟩⟩⟩
      ⟨γ₂, ⟨⟨a.rawRes r X.1, a.rawRes_dom r X.2.1.down⟩⟩⟩ :=
  ⟨r, a.rawRes_R r X.2.1.down⟩

/-- The raw restriction of an element of a `sigma` code along an edge: both components. -/
noncomputable def sigmaRes {p q : K.P} {h : K.le q p} {γ₁ : Γ.V p} {γ₂ : Γ.V q}
    (r : Γ.R h γ₁ γ₂) (X : (sigmaCode a b γ₁).carrier) : (sigmaCode a b γ₂).carrier :=
  ⟨a.rawRes r X.1, ⟨a.rawRes_dom r X.2.1.down⟩, b.rawRes (sigmaEdge a b r X) X.2.2⟩

theorem sigmaRes_rel {p q : K.P} {h : K.le q p} {γ₁ γ₂ : Γ.V p} {γ₁' γ₂' : Γ.V q}
    (r₁ : Γ.R h γ₁ γ₁') (r₂ : Γ.R h γ₂ γ₂') (e : Γ.R (K.refl p) γ₁ γ₂)
    {X : (sigmaCode a b γ₁).carrier} {Y : (sigmaCode a b γ₂).carrier}
    (H : CodeRel (sigmaCode a b γ₁) (sigmaCode a b γ₂) X Y) :
    CodeRel (sigmaCode a b γ₁') (sigmaCode a b γ₂') (sigmaRes a b r₁ X) (sigmaRes a b r₂ Y) :=
  ⟨a.rawRes_rel r₁ r₂ e H.1,
    b.rawRes_rel (sigmaEdge a b r₁ X) (sigmaEdge a b r₂ Y)
      (edge (A := ElCode a) (a := ⟨⟨X.1, X.2.1.down⟩⟩) (a' := ⟨⟨Y.1, Y.2.1.down⟩⟩) e
      (ElCode.R_of_rel a e H.1)) H.2⟩

theorem sigmaRes_self {p : K.P} {γ γ' : Γ.V p} (r : Γ.R (K.refl p) γ γ')
    {X : (sigmaCode a b γ).carrier} (H : CodeRel (sigmaCode a b γ) (sigmaCode a b γ) X X) :
    CodeRel (sigmaCode a b γ) (sigmaCode a b γ') X (sigmaRes a b r X) :=
  ⟨a.rawRes_self r H.1, b.rawRes_self (sigmaEdge a b r X) H.2⟩

theorem sigmaRes_trans {p q s : K.P} {h : K.le q p} {h' : K.le s q} {γ₁ : Γ.V p}
    {γ₂ : Γ.V q} {γ₃ γ₃' : Γ.V s} (r₁ : Γ.R h γ₁ γ₂) (r₂ : Γ.R h' γ₂ γ₃)
    (r₃ : Γ.R (K.trans h' h) γ₁ γ₃') {X : (sigmaCode a b γ₁).carrier}
    (H : CodeRel (sigmaCode a b γ₁) (sigmaCode a b γ₁) X X) :
    CodeRel (sigmaCode a b γ₃) (sigmaCode a b γ₃') (sigmaRes a b r₂ (sigmaRes a b r₁ X)) (sigmaRes a b r₃ X) :=
  ⟨a.rawRes_trans r₁ r₂ r₃ H.1,
    b.rawRes_trans (sigmaEdge a b r₁ X) (sigmaEdge a b r₂ (sigmaRes a b r₁ X)) (sigmaEdge a b r₃ X) H.2⟩

/-- The presheaf of `sigma` codes at a stage and an element of the context. -/
noncomputable def sigmaPresheaf {p : K.P} (γ : Γ.V p) : CodePresheaf K p where
  c := fun _ h => sigmaCode a b (Γ.res h γ)
  ρ := fun _ _ h h' => sigmaRes a b (resEdge h h' γ)
  ρ_rel := fun _ _ _ _ {_ _} H => sigmaRes_rel a b _ _ (Γ.R_refl _ _) H
  ρ_refl := fun _ h {_} H => rel_symm (sigmaCode a b (Γ.res h γ)).2.2
    (sigmaRes_self a b (resEdge h (K.refl _) γ) H)
  ρ_trans := fun _ _ _ h h' h'' {_} H =>
    sigmaRes_trans a b (resEdge h h' γ) (resEdge (K.trans h' h) h'' γ) (resEdge h (K.trans h'' h') γ) H

/-- The code of the dependent sum, as a term of the universe. -/
noncomputable def Tm.codeSigma : Tm Γ (Ty.U Γ) where
  V := fun _ γ => sigmaPresheaf a b γ
  R := fun {_ _ h γ γ'} r =>
    ⟨fun _ h' => sigmaCode_eq a b (Γ.R_func (Γ.res_R (K.trans h' h) γ)
        (Γ.R_trans r (Γ.res_R h' γ'))),
      fun _ _ h' h'' _ _ H => sigmaRes_rel a b (resEdge (K.trans h' h) h'' γ) (resEdge h' h'' γ')
        (Γ.R_func (Γ.res_R (K.trans h' h) γ) (Γ.R_trans r (Γ.res_R h' γ'))) H⟩

end Sigma

section SigmaIso

variable (a : Tm Γ (Ty.U Γ)) (b : Tm (ext Γ (ElCode a)) (Ty.U (ext Γ (ElCode a))))

/-- The edge from the chosen restriction along the identity to the element itself. -/
theorem resReflEdge {p : K.P} (γ : Γ.V p) : Γ.R (K.refl p) (Γ.res (K.refl p) γ) γ :=
  Γ.R_func (Γ.res_R (K.refl p) γ) (Γ.R_refl p γ)

/-- An element of a `sigma` code as a pair of elements of the decodings. -/
def sigToPair {q : K.P} {γ : Γ.V q} (X : (sigmaCode a b γ).carrier)
    (H : CodeRel (sigmaCode a b γ) (sigmaCode a b γ) X X) : (Ty.sigma (ElCode a) (ElCode b)).V q γ :=
  ⟨⟨⟨X.1, X.2.1.down⟩⟩, ⟨⟨X.2.2, H.2⟩⟩⟩

/-- A pair of elements of the decodings as an element of a `sigma` code. -/
def pairToSig {q : K.P} {γ : Γ.V q} (P : (Ty.sigma (ElCode a) (ElCode b)).V q γ) :
    (sigmaCode a b γ).carrier :=
  ⟨P.1.down.1, ⟨P.1.down.2⟩, P.2.down.1⟩

theorem pairToSig_dom {q : K.P} {γ : Γ.V q} (P : (Ty.sigma (ElCode a) (ElCode b)).V q γ) :
    CodeRel (sigmaCode a b γ) (sigmaCode a b γ) (pairToSig a b P) (pairToSig a b P) :=
  ⟨P.1.down.2, P.2.down.2⟩

/-- The relation of the sum of the decodings from the raw restriction of codes. -/
theorem sig_R_of {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' γ'' : Γ.V q} (r : Γ.R h γ γ')
    (r'' : Γ.R h γ γ'') (X : (sigmaCode a b γ).carrier) (HX : CodeRel (sigmaCode a b γ) (sigmaCode a b γ) X X)
    (Y : (sigmaCode a b γ').carrier) (HY : CodeRel (sigmaCode a b γ') (sigmaCode a b γ') Y Y)
    (H : CodeRel (sigmaCode a b γ'') (sigmaCode a b γ') (sigmaRes a b r'' X) Y) :
    (Ty.sigma (ElCode a) (ElCode b)).R r (sigToPair a b X HX) (sigToPair a b Y HY) :=
  ⟨ElCode.R_of_rawRes a r r'' H.1, ElCode.R_of_rawRes b _ (sigmaEdge a b r'' X) H.2⟩

/-- Conversely. -/
theorem sig_of_R {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' γ'' : Γ.V q} (r : Γ.R h γ γ')
    (r'' : Γ.R h γ γ'') (P : (Ty.sigma (ElCode a) (ElCode b)).V p γ)
    (Q : (Ty.sigma (ElCode a) (ElCode b)).V q γ') (H : (Ty.sigma (ElCode a) (ElCode b)).R r P Q) :
    CodeRel (sigmaCode a b γ'') (sigmaCode a b γ') (sigmaRes a b r'' (pairToSig a b P)) (pairToSig a b Q) :=
  ⟨ElCode.rawRes_of_R a r r'' H.fst, ElCode.rawRes_of_R b _ (sigmaEdge a b r'' (pairToSig a b P)) H.snd⟩

/-- The decoding of the `sigma` code is the dependent sum of the decodings. -/
noncomputable def ElCode.codeSigmaIso :
    Ty.Iso (ElCode (Tm.codeSigma a b)) (Ty.sigma (ElCode a) (ElCode b)) where
  to := fun _ γ X => sigToPair a b (sigmaRes a b (resReflEdge γ) X.down.1)
    (sigmaRes_rel a b _ _ (Γ.R_refl _ _) X.down.2)
  inv := fun _ γ P => ⟨⟨sigmaRes a b (Γ.R_symm (resReflEdge γ)) (pairToSig a b P),
    sigmaRes_rel a b _ _ (Γ.R_refl _ _) (pairToSig_dom a b P)⟩⟩
  to_R := fun {p q h γ γ'} r {X Y} H => by
    have dX := X.down.2
    have dY := Y.down.2
    have t₁ := sigmaRes_trans a b (resReflEdge γ) (Γ.res_R h γ) (resEdge (K.refl p) h γ) dX
    have t₃ := sigmaRes_self a b (resReflEdge γ') dY
    have Ea := sigmaCode_eq a b (Γ.R_func (Γ.res_R h γ)
      (Γ.R_trans r (Γ.R_symm (resReflEdge γ'))))
    have Eb := sigmaCode_eq a b (resReflEdge γ')
    exact sig_R_of a b r (Γ.res_R h γ) _ _ _ _
      (rel_trans (sigmaCode a b (Γ.res h γ)).2.2 (eq_trans Ea Eb) t₁ (rel_trans Ea Eb H t₃))
  inv_R := fun {p q h γ γ'} r {P Q} H => by
    have h₁ := sig_of_R a b r (Γ.res_R h γ) P Q H
    have t₁ := sigmaRes_trans a b (Γ.R_symm (resReflEdge γ)) (resEdge (K.refl p) h γ)
      (Γ.res_R h γ) (pairToSig_dom a b P)
    have t₃ := sigmaRes_self a b (Γ.R_symm (resReflEdge γ')) (pairToSig_dom a b Q)
    have Ea := sigmaCode_eq a b (Γ.R_func (Γ.res_R h γ) r)
    have Eb := sigmaCode_eq a b (Γ.R_symm (resReflEdge γ'))
    exact rel_trans (sigmaCode a b (Γ.res h γ)).2.2 (eq_trans Ea Eb) t₁ (rel_trans Ea Eb h₁ t₃)
  inv_to := fun p γ X => by
    have dX := X.down.2
    have e₀ := resReflEdge γ
    have dA := sigmaRes_rel a b e₀ e₀ (Γ.R_refl _ _) dX
    have dB := sigmaRes_rel a b (Γ.R_symm e₀) (Γ.R_symm e₀) (Γ.R_refl _ _) dA
    have E := (sigmaCode a b (Γ.res (K.refl p) γ)).2.2
    have c₁ := rel_symm E (sigmaRes_self a b (resEdge (K.refl p) (K.refl p) γ) dB)
    have c₂ := sigmaRes_trans a b e₀ (Γ.R_symm e₀) (Γ.R_refl p _) dX
    have c₃ := rel_symm E (sigmaRes_self a b (Γ.R_refl p _) dX)
    exact rel_trans E E c₁ (rel_trans E E c₂ c₃)
  to_inv := fun p γ P => by
    have dP := pairToSig_dom a b P
    have e₀ := resReflEdge γ
    have dB := sigmaRes_rel a b (Γ.R_symm e₀) (Γ.R_symm e₀) (Γ.R_refl _ _) dP
    have dC := sigmaRes_rel a b e₀ e₀ (Γ.R_refl _ _) dB
    have E := (sigmaCode a b γ).2.2
    have c₁ := rel_symm E (sigmaRes_self a b (Γ.R_refl p γ) dC)
    have c₂ := sigmaRes_trans a b (Γ.R_symm e₀) e₀ (Γ.R_refl p γ) dP
    have c₃ := rel_symm E (sigmaRes_self a b (Γ.R_refl p γ) dP)
    exact sig_R_of a b (Γ.R_refl p γ) (Γ.R_refl p γ) _ dC (pairToSig a b P) dP
      (rel_trans E E c₁ (rel_trans E E c₂ c₃))

end SigmaIso

end Sheaf
