/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.Quotient
import Sheaf.Glue.Constant
import Sheaf.Glue.BaseFamilies
import Sheaf.Glue.Universe

/-!
# The universe of sheaves with gluing: decoding of propositions and derived sums

Let `K` be a preorder with a topology. This file derives formers of the universe of `Sheaf/Glue/Cast.lean` from the
base families of `Sheaf/Glue/BaseFamilies.lean` and `Sheaf/Glue/Constant.lean`.

* `Cd.prfO P`: the code of the proofs of a raw element `P` of the type of propositions `Base.omega`. It is a code of
  the universe when `P` is an element (`Cd.prfO_ok`), related propositions have equal codes (`Cd.prfO_congr`), and it
  has an element at a stage exactly when the proposition holds there (`Cd.el_prfO_iff`). Conversely the propositions
  of a code of proofs of the universe are an element of the type of propositions (`Cd.ofPrf`, `Cd.ofPrf_el`), and
  the two maps are inverse (`Cd.prfO_ofPrf`, `Cd.ofPrf_prfO`): the type of propositions is a universe of
  propositions with decoding `prf`.
* `CFam`: a family of codes over the values of a constant sheaf, a code at every stage below a stage `p` for every
  value. The codes have no restriction to a later stage (a base code at `p` gives no base code below `p`), so the
  summands are given at every stage, coherently (`CFam.Good`): this is an element of the universe at `p`, as in
  `Sheaf/Glue/Universe.lean`, for every value.
* `Cd.coprod F`: the sum of the family, derived: the dependent sum over the constant sheaf of the family of codes
  `CFam.br` defined by recursion on the local element: a leaf of value `v` gives the code of `v`, a gluing gives the
  glued code of the family of its components. It is a code of the universe (`Cd.coprod_ok`), the former respects
  the equality of codes (`Cd.coprod_congr`), it has injections (`Cd.inj`, `Cd.inj_el`, `Cd.inj_rel`) that are
  disjoint (`Cd.inj_disjoint`) and jointly surjective on a cover (`Cd.coprod_locally_inj`), and a case analysis into
  a code of the universe (`Cd.ccase`, `Cd.ccase_el`, `Cd.ccase_rel`, `Cd.ccase_inj`).
* `Cd.sumc`: the binary sum, the case of the sheaf of booleans, with `Cd.inl`, `Cd.inr`, `Cd.sumCase`.
* `Base.boolOmega`: a base family with the booleans and the propositions; it has the elements, the amalgamation
  and the cast, by composition of the instances.

The base family of the sum is `Base.sum (Base.const X) Bs₀` (`CBase X Bs₀`) for an arbitrary base family `Bs₀`, with
the base code `Sum.inl i` of the constant sheaf of `X i`.
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K]

/-! ## Decoding of propositions -/

namespace Cd

section Props

variable (Bs : Base.{v, u} K) {p p' : K.P}

/-- The code of the proofs of a raw element of the type of propositions: the proposition at every stage. -/
def prfO (P : OSec.{v, u} p) : Cd Bs p (fun _ _ => PUnit.{max v u + 1}) :=
  .prf (fun q h => (P q h).down)

/-- The raw element of the type of propositions of a family of propositions. -/
def ofPrf (G : ∀ q, K.le q p → Prop) : OSec.{v, u} p :=
  fun q h => ⟨G q h⟩

variable {Bs}

/-- The decoding of the propositions of a code of proofs is that code. -/
theorem prfO_ofPrf (G : ∀ q, K.le q p → Prop) : prfO Bs (ofPrf.{v, u} G) = .prf G :=
  rfl

omit [Topology K] in
/-- The propositions of the decoding of a raw element of the type of propositions are that raw element. -/
theorem ofPrf_prfO (P : OSec.{v, u} p) : ofPrf.{v, u} (fun q h => (P q h).down) = P :=
  rfl

/-- The codes of proofs of two raw elements of the type of propositions are equal at a stage exactly when the raw
elements are related there. -/
theorem eq_prfO_iff (P : OSec.{v, u} p) (P' : OSec.{v, u} p') (q : K.P) (h : K.le q p) (h' : K.le q p') :
    eq (prfO Bs P) (prfO Bs P') q h h' ↔
      ORel.{v, u} (q := q) (fun s k => P s (K.trans k h)) (fun s k => P' s (K.trans k h')) :=
  Iff.rfl

/-- Related propositions have equal codes of proofs. The relation is that of the base family `Base.omega`. -/
theorem prfO_congr (t : (Base.omega.{v, u} (K := K)).T p) (t' : (Base.omega.{v, u} (K := K)).T p')
    {P : Sec.{v, u} (Base.omega.L t) p (K.refl p)} {P' : Sec.{v, u} (Base.omega.L t') p' (K.refl p')} {q : K.P}
    {h : K.le q p} {h' : K.le q p'} (R : Base.omega.r t t' q h h' (rs P h) (rs P' h')) :
    eq (prfO Bs P) (prfO Bs P') q h h' :=
  R

/-- The equality of two codes of proofs is the relation of their propositions in the type of propositions. -/
theorem eq_prf_iff (G : ∀ q, K.le q p → Prop) (G' : ∀ q, K.le q p' → Prop) (q : K.P) (h : K.le q p)
    (h' : K.le q p') :
    eq (Cd.prf (Bs := Bs) G) (.prf G') q h h' ↔
      ORel.{v, u} (q := q) (fun s k => ofPrf.{v, u} G s (K.trans k h)) (fun s k => ofPrf.{v, u} G' s (K.trans k h')) :=
  Iff.rfl

variable [Base.Strict Bs]

/-- The elements of the code of proofs: the proposition holds at every stage below. -/
theorem el_prfO (P : OSec.{v, u} p) (q : K.P) (h : K.le q p)
    (w : Sec.{v, u} (fun _ _ => PUnit.{max v u + 1}) q h) :
    el (prfO Bs P) q h w ↔ ∀ s (k : K.le s q), (P s (K.trans k h)).down :=
  Iff.rfl

/-- The code of the proofs of an element of the type of propositions is a code of the universe. -/
theorem prfO_ok {P : OSec.{v, u} p} (hP : OEl P) : Ok (prfO Bs P) :=
  ⟨fun q h H => hP.2 q h H, fun q h H s k => hP.1 q h s k H⟩

/-- The code of the proofs of an element of the type of propositions has an element at a stage exactly when the
proposition holds at that stage; every raw element is then an element. -/
theorem el_prfO_iff {P : OSec.{v, u} p} (hP : OEl P) (q : K.P) (h : K.le q p)
    (w : Sec.{v, u} (fun _ _ => PUnit.{max v u + 1}) q h) : el (prfO Bs P) q h w ↔ (P q h).down :=
  ⟨fun H => H q (K.refl q), fun H s k => hP.1 q h s k H⟩

/-- The propositions of a code of proofs of the universe are an element of the type of propositions. -/
theorem ofPrf_el {G : ∀ q, K.le q p → Prop} (o : Ok (Cd.prf (Bs := Bs) G)) : OEl (ofPrf.{v, u} G) :=
  ⟨fun s k t kt H => o.2 s k H t kt, fun s k H => o.1 s k H⟩

/-- A code of proofs of the universe is equal to the decoding of its element of the type of propositions. -/
theorem eq_prfO_ofPrf {G : ∀ q, K.le q p → Prop} (o : Ok (Cd.prf (Bs := Bs) G)) (q : K.P) (h : K.le q p) :
    eq (prfO Bs (ofPrf.{v, u} G)) (.prf G) q h h :=
  ok_refl (.prf G) o q h

end Props

end Cd

/-! ## A universe that contains the booleans and the propositions -/

section BoolOmega

/-- A base family with the booleans, the propositions and one more code. -/
abbrev Base.boolOmega : Base.{v, u} K :=
  Base.sum Base.bool.{v, u} (Base.sum Base.omega.{v, u} Base.single.{v, u})

/-- The elements of the base family with the booleans and the propositions. -/
example : Base.Strict (Base.boolOmega.{v, u} (K := K)) :=
  inferInstance

/-- The amalgamation and the cast of the base family with the booleans and the propositions. -/
def Base.Amalg.boolOmega : Base.Amalg (Base.boolOmega.{v, u} (K := K)) :=
  Base.Amalg.sum (Base.Amalg.const.{v, u} (fun _ : PUnit.{max v u + 1} => ULift.{max v u} Bool))
    (Base.Amalg.sum Base.Amalg.omega Base.Amalg.single)

variable {p p' : K.P}

/-- The code of the booleans. -/
abbrev boolc (p : K.P) : Cd (Base.boolOmega.{v, u} (K := K)) p ((Base.bool.{v, u} (K := K)).L PUnit.unit) :=
  Cd.base (Bs := Base.boolOmega.{v, u} (K := K)) (p := p) (Sum.inl PUnit.unit)

/-- The code of the type of propositions. -/
abbrev omegac (p : K.P) : Cd (Base.boolOmega.{v, u} (K := K)) p ((Base.omega.{v, u} (K := K)).L PUnit.unit) :=
  Cd.base (Bs := Base.boolOmega.{v, u} (K := K)) (p := p) (Sum.inr (Sum.inl PUnit.unit))

/-- The code of the booleans is a code of the universe. -/
theorem boolc_ok (p : K.P) : (boolc.{v, u} p).Ok :=
  fun _ _ => Loc.unit fun _ _ => rfl

/-- The code of the type of propositions is a code of the universe. -/
theorem omegac_ok (p : K.P) : (omegac.{v, u} p).Ok :=
  fun _ _ => trivial

/-- The two booleans are elements of the code of the booleans. -/
theorem boolc_el (b : Bool) (q : K.P) (h : K.le q p) : (boolc.{v, u} p).el q h (Base.boolEl.{v, u} b q h) :=
  Base.constEl_el (X := fun _ : PUnit.{max v u + 1} => ULift.{max v u} Bool) (i := PUnit.unit) ⟨b⟩ q h

/-- The booleans `true` and `false` are related at a stage exactly when the empty sieve covers it. -/
theorem boolc_true_false (q : K.P) (h : K.le q p) (h' : K.le q p') :
    Cd.rel (boolc.{v, u} p) (boolc.{v, u} p') q h h' (Base.boolEl.{v, u} true q h) (Base.boolEl.{v, u} false q h') ↔
      Bot q :=
  Base.bool_true_false q h h'

/-- The elements of the code of the type of propositions are the closed sieves. -/
theorem omegac_el (q : K.P) (h : K.le q p) (P : OSec.{v, u} q) : (omegac.{v, u} p).el q h P ↔ OEl P :=
  Iff.rfl

/-- The code of the booleans and the code of the type of propositions are equal exactly where the empty sieve
covers. -/
theorem boolc_omegac (q : K.P) (h : K.le q p) (h' : K.le q p') :
    Cd.eq (boolc.{v, u} p) (omegac.{v, u} p') q h h' ↔ Bot q :=
  Iff.rfl

/-- In the universe with the booleans and the propositions, the decoding of an element of the type of propositions
is a code of the universe. -/
theorem prfO_boolOmega_ok {P : OSec.{v, u} p} (hP : (omegac.{v, u} p).el p (K.refl p) P) :
    (Cd.prfO (Base.boolOmega.{v, u} (K := K)) P).Ok :=
  Cd.prfO_ok hP

end BoolOmega

/-! ## Families of codes over the values of a constant sheaf -/

section Fam

variable {ι : Type (max v u)}

/-- The base family of the derived sum: the constant sheaves of `X` together with a base family `Bs₀`. -/
abbrev CBase (X : ι → Type (max v u)) (Bs₀ : Base.{v, u} K) : Base.{v, u} K :=
  Base.sum (Base.const.{v, u} X) Bs₀

/-- A family of codes over the values of the constant sheaf of `X i`: for every value a code at every stage below
`p`. The codes have no restriction to a later stage, so the code at every stage is part of the data. -/
structure CFam (X : ι → Type (max v u)) (Bs₀ : Base.{v, u} K) (i : ι) (p : K.P) : Type (max v u + 1) where
  /-- The types of the local values. -/
  L : X i → ∀ q, K.le q p → ∀ s, K.le s q → Type (max v u)
  /-- The code of a value at a stage. -/
  cd : ∀ (a : X i) q (h : K.le q p), Cd (CBase.{v, u} X Bs₀) q (L a q h)

variable {X : ι → Type (max v u)} {Bs₀ : Base.{v, u} K} [Base.Strict Bs₀] {i : ι} {p p' : K.P}

/-- The codes of the family are codes of the universe, and the code at a stage is equal to the code at every later
stage: for every value, an element of the universe at `p`. -/
structure CFam.Good (F : CFam.{v, u} X Bs₀ i p) : Prop where
  ok : ∀ a q h, (F.cd a q h).Ok
  coh : ∀ a q (h : K.le q p) s (k : K.le s q), Cd.eq (F.cd a q h) (F.cd a s (K.trans k h)) s k (K.refl s)

/-- Two families have equal codes at every value, at the stages below `q₀`. -/
def CFam.Link (F : CFam.{v, u} X Bs₀ i p) (F' : CFam.{v, u} X Bs₀ i p') (q₀ : K.P) : Prop :=
  ∀ a u (k : K.le u p) (k' : K.le u p'), K.le u q₀ → Cd.eq (F.cd a u k) (F'.cd a u k') u (K.refl u) (K.refl u)

/-- A family of codes of the universe is linked to itself. -/
theorem CFam.Link.refl {F : CFam.{v, u} X Bs₀ i p} (g : F.Good) (q₀ : K.P) : F.Link F q₀ :=
  fun a u k _ _ => Cd.ok_refl _ (g.ok a u k) u (K.refl u)

/-- The codes of two linked families at equal values, at any two stages, are equal below both. -/
theorem CFam.cd_eq {F : CFam.{v, u} X Bs₀ i p} {F' : CFam.{v, u} X Bs₀ i p'} (g : F.Good) (g' : F'.Good)
    {q₀ : K.P} (lk : F.Link F' q₀) {a a' : X i} (e : a = a') {s s' : K.P} (hs : K.le s p) (hs' : K.le s' p')
    {t : K.P} (kt : K.le t s) (kt' : K.le t s') (kq : K.le t q₀) :
    Cd.eq (F.cd a s hs) (F'.cd a' s' hs') t kt kt' := by
  cases e
  exact Cd.eq_trans _ _ _ (g.coh a s hs t kt)
    (Cd.eq_trans _ _ _ (lk a t _ _ kq) (Cd.eq_symm _ _ (g'.coh a s' hs' t kt')))

/-- The types of the local values of the code of a local element of the constant sheaf. -/
def CFam.brL (F : CFam.{v, u} X Bs₀ i p) :
    {s : K.P} → {hs : K.le s p} → LE.{v, u} (ConstL.{v, u} X i p) s hs → ∀ t, K.le t s → Type (max v u)
  | s, hs, .ret x => F.L (x s (K.refl s)) s hs
  | _, _, .gn C c => fun t kt => (m : C.C t kt) → Sec.{v, u} (CFam.brL F (c t kt m)) t (K.refl t)

/-- The code of a local element of the constant sheaf, by recursion: a leaf gives the code of its value, a gluing
gives the glued code of the codes of its components. -/
def CFam.br (F : CFam.{v, u} X Bs₀ i p) :
    {s : K.P} → {hs : K.le s p} → (τ : LE.{v, u} (ConstL.{v, u} X i p) s hs) → Cd (CBase.{v, u} X Bs₀) s (F.brL τ)
  | s, hs, .ret x => F.cd (x s (K.refl s)) s hs
  | _, _, .gn C c => .glue C (fun t kt m => CFam.br F (c t kt m))

/-- Related local elements that are elements have equal codes, for two linked families: by induction on the two
trees. -/
theorem CFam.br_eq {F : CFam.{v, u} X Bs₀ i p} {F' : CFam.{v, u} X Bs₀ i p'} (g : F.Good) (g' : F'.Good)
    {q₀ : K.P} (lk : F.Link F' q₀) {s : K.P} {hs : K.le s p} (τ : LE.{v, u} (ConstL.{v, u} X i p) s hs) :
    LE.elN (ConstE.{v, u} X i) (ConstQ.{v, u} X i i) τ → ∀ {s' : K.P} {hs' : K.le s' p'}
      (τ' : LE.{v, u} (ConstL.{v, u} X i p') s' hs'), LE.elN (ConstE.{v, u} X i) (ConstQ.{v, u} X i i) τ' →
      ∀ (t : K.P) (kt : K.le t s) (kt' : K.le t s'), K.le t q₀ → LE.NR (ConstQ.{v, u} X i i) τ τ' t kt kt' →
      Cd.eq (F.br τ) (F'.br τ') t kt kt' := by
  induction τ with
  | @ret s₀ h₀ x =>
    intro e s' hs' τ'
    induction τ' with
    | @ret s₁ h₁ x' =>
      intro e' t kt kt' kq H
      refine Cd.eq_loc _ _ t kt kt' (Loc.mono (fun u ku G => ?_) H)
      exact G.elim fun ei A => CFam.cd_eq g g' lk
        ((e u _).symm.trans (((constTp_self ei).1 A).trans (e' u _))) h₀ h₁ (K.trans ku kt) (K.trans ku kt')
        (K.trans ku kq)
    | gn C' c' ih =>
      intro e' t kt kt' kq H
      refine Cd.eq_loc _ _ t kt kt' (Loc.mono (fun u ku G => ?_) (Loc.her H))
      exact Cd.eq_glue_right_of (F.cd (x s₀ (K.refl s₀)) s₀ h₀) (g.ok _ _ _) C'
        (fun t kt m => F'.br (c' t kt m)) u (K.trans ku kt) (K.trans ku kt')
        (fun w kw m' => ih w _ m' (e'.1 w _ m') w _ (K.refl w) (K.trans kw (K.trans ku kq)) (G w kw m'))
  | @gn s₀ h₀ C c ih =>
    intro e s' hs' τ'
    cases τ' with
    | ret x' =>
      intro e' t kt kt' kq H
      refine Cd.eq_loc _ _ t kt kt' (Loc.mono (fun u ku G => ?_) (Loc.her H))
      exact Cd.eq_symm _ _ (Cd.eq_glue_right_of (F'.cd (x' s' (K.refl s')) s' hs') (g'.ok _ _ _) C
        (fun t kt m => F.br (c t kt m)) u (K.trans ku kt') (K.trans ku kt)
        (fun w kw m => Cd.eq_symm _ _ (ih w _ m (e.1 w _ m) (.ret x') e' w (K.refl w) _
          (K.trans kw (K.trans ku kq)) (G w kw m))))
    | gn C' c' =>
      intro e' t kt kt' kq H
      exact Loc.mono (fun u ku G w kw =>
        ⟨fun m m' => ih _ _ m (e.1 _ _ m) _ (e'.1 _ _ m') _ _ _ (K.trans kw (K.trans ku kq)) ((G w kw).1 m m'),
          fun m m' => ih _ _ m (e.1 _ _ m) _ (e'.1 _ _ m') _ _ _ (K.trans kw (K.trans ku kq))
            ((G w kw).2 m m')⟩) H

/-- The code of a local element that is an element is a code of the universe. -/
theorem CFam.br_ok {F : CFam.{v, u} X Bs₀ i p} (g : F.Good) {s : K.P} {hs : K.le s p}
    (τ : LE.{v, u} (ConstL.{v, u} X i p) s hs) :
    LE.elN (ConstE.{v, u} X i) (ConstQ.{v, u} X i i) τ → (F.br τ).Ok := by
  induction τ with
  | ret x => exact fun _ => g.ok _ _ _
  | gn C c ih =>
    exact fun e => ⟨fun u k m => ih u k m (e.1 u k m), fun u k m w kw m' =>
      CFam.br_eq g g (CFam.Link.refl g w) (c u k m) (e.1 u k m) (c w _ m') (e.1 w _ m') w kw (K.refl w) (K.refl w)
        (e.2 u k m w kw m')⟩

/-- Composition of the relations of the trees of constant families at one index, over three stages. -/
theorem constNR_trans {p₁ p₂ p₃ : K.P} {s₁ : K.P} {hs₁ : K.le s₁ p₁} {τ₁ : LE.{v, u} (ConstL.{v, u} X i p₁) s₁ hs₁}
    {s₂ : K.P} {hs₂ : K.le s₂ p₂} {τ₂ : LE.{v, u} (ConstL.{v, u} X i p₂) s₂ hs₂} {s₃ : K.P} {hs₃ : K.le s₃ p₃}
    {τ₃ : LE.{v, u} (ConstL.{v, u} X i p₃) s₃ hs₃} {t : K.P} {k₁ : K.le t s₁} {k₂ : K.le t s₂} {k₃ : K.le t s₃}
    (A : LE.NR (ConstQ.{v, u} X i i) τ₁ τ₂ t k₁ k₂) (B : LE.NR (ConstQ.{v, u} X i i) τ₂ τ₃ t k₂ k₃) :
    LE.NR (ConstQ.{v, u} X i i) τ₁ τ₃ t k₁ k₃ :=
  LE.NR_trans (Q₁₂ := ConstQ.{v, u} X i i) (Q₂₃ := ConstQ.{v, u} X i i) (Q₁₃ := ConstQ.{v, u} X i i)
    (fun _ _ _ _ _ _ _ a b => ConstQ.trans a b) A B

/-- The trees at their own stages of two elements of constant sheaves whose restrictions are related are
related. -/
theorem const_nr_of_sr {s s' : K.P} {hs : K.le s p} {hs' : K.le s' p'}
    {x : Sec.{v, u} (LE.{v, u} (ConstL.{v, u} X i p)) s hs} {x' : Sec.{v, u} (LE.{v, u} (ConstL.{v, u} X i p')) s' hs'}
    (d : LE.elS (ConstE.{v, u} X i) (ConstQ.{v, u} X i i) x)
    (d' : LE.elS (ConstE.{v, u} X i) (ConstQ.{v, u} X i i) x') {t : K.P} (kt : K.le t s) (kt' : K.le t s')
    (R : LE.SR (ConstQ.{v, u} X i i) (rs x kt) (rs x' kt')) :
    LE.NR (ConstQ.{v, u} X i i) (x s (K.refl s)) (x' s' (K.refl s')) t kt kt' :=
  LE.NR_loc _ _ (Loc.mono (fun u ku G =>
    constNR_trans (constNR_trans ((d s (K.refl s)).2 u (K.trans ku kt)) (G u (K.refl u)).1)
      (ConstQ.nr_symm ((d' s' (K.refl s')).2 u (K.trans ku kt')))) R)

end Fam

/-! ## The sum of a family of codes over a constant sheaf -/

namespace Cd

section Coprod

variable {ι : Type (max v u)} {X : ι → Type (max v u)} {Bs₀ : Base.{v, u} K} [Base.Strict Bs₀] {i : ι} {p p' : K.P}

/-- The domain of the derived sum: the elements of the constant sheaf. -/
abbrev CDom (X : ι → Type (max v u)) (i : ι) (p : K.P) :
    ∀ q (h : K.le q p), Sec.{v, u} (LE.{v, u} (ConstL.{v, u} X i p)) q h → Prop :=
  fun _ _ x => LE.elS (ConstE.{v, u} X i) (ConstQ.{v, u} X i i) x

/-- The local values of the derived sum: an element of the constant sheaf and a raw element of the code of its
tree. -/
abbrev _root_.Sheaf.Glue.CFam.sumL (F : CFam.{v, u} X Bs₀ i p) : ∀ q, K.le q p → Type (max v u) :=
  fun q h => (x : Sec.{v, u} (LE.{v, u} (ConstL.{v, u} X i p)) q h) × (_ : PLift (CDom.{v, u} X i p q h x)) ×
    Sec.{v, u} (F.brL (x q (K.refl q))) q (K.refl q)

/-- The code of the constant sheaf of `X i` in the base family of the sum. -/
abbrev constc (X : ι → Type (max v u)) (Bs₀ : Base.{v, u} K) (i : ι) (p : K.P) :
    Cd (CBase.{v, u} X Bs₀) p (LE.{v, u} (ConstL.{v, u} X i p)) :=
  Cd.base (Bs := CBase.{v, u} X Bs₀) (p := p) (Sum.inl i)

/-- The sum of a family of codes over the values of a constant sheaf: the dependent sum over the constant sheaf of
the codes of the local elements. -/
abbrev coprod (F : CFam.{v, u} X Bs₀ i p) : Cd (CBase.{v, u} X Bs₀) p F.sumL :=
  .sigma (CDom.{v, u} X i p) (constc.{v, u} X Bs₀ i p) (fun q _ x _ => F.br (x q (K.refl q)))

variable {F : CFam.{v, u} X Bs₀ i p} {F' : CFam.{v, u} X Bs₀ i p'}

/-- The family of the codes of the local elements is coherent. -/
theorem coprod_coh (g : F.Good) :
    Coh (D := CDom.{v, u} X i p) (constc.{v, u} X Bs₀ i p) (fun q _ x _ => F.br (x q (K.refl q))) :=
  fun s _ _ d t kt _ d' R =>
    CFam.br_eq g g (CFam.Link.refl g t) _ (d s (K.refl s)).1 _ (d' t (K.refl t)).1 t kt (K.refl t) (K.refl t)
      (const_nr_of_sr d d' kt (K.refl t) R)

/-- The sum of a family of codes of the universe is a code of the universe. -/
theorem coprod_ok (g : F.Good) : Ok (coprod F) :=
  ⟨fun _ _ => Loc.unit fun _ _ => rfl, fun _ _ _ => Iff.rfl,
    fun q _ _ d => CFam.br_ok g _ (d q (K.refl q)).1, coprod_coh g⟩

/-- The sum former respects the equality of codes: the sums of two families whose codes are equal below a stage
are equal at that stage. -/
theorem coprod_congr (S : Base.Amalg (CBase.{v, u} X Bs₀)) (g : F.Good) (g' : F'.Good) {q : K.P} {h : K.le q p}
    {h' : K.le q p'} (lk : F.Link F' q) : eq (coprod F) (coprod F') q h h' :=
  sigma_congr S (coprod_ok g) (coprod_ok g') (Loc.unit fun _ _ => rfl) (fun s k _ _ d d' R =>
    CFam.br_eq g g' lk _ (d s (K.refl s)).1 _ (d' s (K.refl s)).1 s (K.refl s) (K.refl s) k
      (const_nr_of_sr d d' (K.refl s) (K.refl s) R))

/-! ### The relation of two elements of the sum -/

/-- The first components and the second components of two raw elements of the sum are related at a stage. -/
def CDiag (F : CFam.{v, u} X Bs₀ i p) {q : K.P} {h : K.le q p} (z z' : Sec.{v, u} F.sumL q h) (s : K.P)
    (k : K.le s q) : Prop :=
  rel (constc.{v, u} X Bs₀ i p) (constc.{v, u} X Bs₀ i p) s (K.trans k h) (K.trans k h) (z s k).1 (z' s k).1 ∧
    rel (F.br ((z s k).1 s (K.refl s))) (F.br ((z' s k).1 s (K.refl s))) s (K.refl s) (K.refl s) (z s k).2.2
      (z' s k).2.2

omit [Base.Strict Bs₀] in
/-- Related raw elements of the sum have related components on a cover. -/
theorem coprod_rel_diag {q : K.P} {h : K.le q p} {z z' : Sec.{v, u} F.sumL q h}
    (R : rel (coprod F) (coprod F) q h h z z') : Loc q (CDiag F z z') :=
  Loc.mono (fun s _ G => ⟨(G s (K.refl s)).1.1, (G s (K.refl s)).1.2⟩) R

/-- Two elements of the sum whose components are related on a cover are related. -/
theorem coprod_rel_intro (g : F.Good) {q : K.P} {h : K.le q p} {z z' : Sec.{v, u} F.sumL q h}
    (hz : el (coprod F) q h z) (hz' : el (coprod F) q h z') (H : Loc q (CDiag F z z')) :
    rel (coprod F) (coprod F) q h h z z' := by
  have e0 : ∀ t (k k' : K.le t p), eq (constc.{v, u} X Bs₀ i p) (constc.{v, u} X Bs₀ i p) t k k' :=
    fun _ _ _ => Loc.unit fun _ _ => rfl
  refine Loc.mono (fun s k G t kt => ?_) (Loc.her H)
  have A := (hz s k).2 t kt
  have A' := (hz' s k).2 t kt
  have D := G t kt
  have E := coprod_coh g s _ (z s k).1 (z s k).2.1.down t kt (z t _).1 (z t _).2.1.down A.1
  have E' := coprod_coh g s _ (z' s k).1 (z' s k).2.1.down t kt (z' t _).1 (z' t _).2.1.down A'.1
  have Ed := coprod_coh g t _ (z t (K.trans kt k)).1 (z t _).2.1.down t (K.refl t) (z' t (K.trans kt k)).1
    (z' t _).2.1.down D.1
  exact ⟨⟨rel_trans _ _ _ (e0 t _ _) (e0 t _ _) A.1 D.1, rel_trans _ _ _ E Ed A.2 D.2⟩,
    ⟨rel_trans _ _ _ (e0 t _ _) (e0 t _ _) D.1 (rel_symm _ _ A'.1),
      rel_trans _ _ _ Ed (eq_symm _ _ E') D.2 (rel_symm _ _ A'.2)⟩⟩

/-! ### The injections -/

section Inj

variable (S : Base.Amalg (CBase.{v, u} X Bs₀)) (g : F.Good) (a : X i) {q : K.P} (h : K.le q p)

/-- The transport of an element of the code of a value at a stage to a later stage: the cast along the coherence of
the family. -/
def _root_.Sheaf.Glue.CFam.tr (y : Sec.{v, u} (F.L a q h) q (K.refl q)) (hy : el (F.cd a q h) q (K.refl q) y)
    (s : K.P) (k : K.le s q) : Sec.{v, u} (F.L a s (K.trans k h)) s (K.refl s) :=
  coe S (g.ok a q h) (g.ok a s (K.trans k h)) (g.coh a q h s k) (rs y k) (el_mono _ hy s k)

variable {a h} {y y' : Sec.{v, u} (F.L a q h) q (K.refl q)} (hy : el (F.cd a q h) q (K.refl q) y)
  (hy' : el (F.cd a q h) q (K.refl q) y')

/-- The transport of an element is an element. -/
theorem _root_.Sheaf.Glue.CFam.tr_el (s : K.P) (k : K.le s q) :
    el (F.cd a s (K.trans k h)) s (K.refl s) (F.tr S g a h y hy s k) :=
  coe_el S (g.ok a q h) (g.ok a s (K.trans k h)) (g.coh a q h s k) (el_mono _ hy s k)

/-- The restriction of an element is related to its transport. -/
theorem _root_.Sheaf.Glue.CFam.tr_rel (s : K.P) (k : K.le s q) :
    rel (F.cd a q h) (F.cd a s (K.trans k h)) s k (K.refl s) (rs y k) (F.tr S g a h y hy s k) :=
  coe_rel S (g.ok a q h) (g.ok a s (K.trans k h)) (g.coh a q h s k) (el_mono _ hy s k)

/-- The transports of related elements are related. -/
theorem _root_.Sheaf.Glue.CFam.tr_congr (R : rel (F.cd a q h) (F.cd a q h) q (K.refl q) (K.refl q) y y') (s : K.P)
    (k : K.le s q) :
    rel (F.cd a s (K.trans k h)) (F.cd a s (K.trans k h)) s (K.refl s) (K.refl s) (F.tr S g a h y hy s k)
      (F.tr S g a h y' hy' s k) :=
  rel_trans _ (F.cd a q h) _ (eq_symm _ _ (g.coh a q h s k)) (g.coh a q h s k)
    (rel_symm _ _ (CFam.tr_rel S g hy s k))
    (rel_trans _ (F.cd a q h) _ (ok_refl _ (g.ok a q h) s k) (g.coh a q h s k)
      (rel_mono _ _ q _ _ y y' R s k) (CFam.tr_rel S g hy' s k))

/-- The transports to a stage and to a later stage are related. -/
theorem _root_.Sheaf.Glue.CFam.tr_tr (s : K.P) (k : K.le s q) (t : K.P) (kt : K.le t s) :
    rel (F.cd a s (K.trans k h)) (F.cd a t (K.trans kt (K.trans k h))) t kt (K.refl t)
      (rs (F.tr S g a h y hy s k) kt) (F.tr S g a h y hy t (K.trans kt k)) :=
  rel_trans _ (F.cd a q h) _ (eq_symm _ _ (eq_mono _ _ s k (K.refl s) (g.coh a q h s k) t kt))
    (g.coh a q h t (K.trans kt k))
    (rel_symm _ _ (rel_mono _ _ s k (K.refl s) _ _ (CFam.tr_rel S g hy s k) t kt))
    (CFam.tr_rel S g hy t (K.trans kt k))

variable (a h) in
/-- The injection of the summand of a value: the constant element of the value and the transports of the
element. -/
def inj (y : Sec.{v, u} (F.L a q h) q (K.refl q)) (hy : el (F.cd a q h) q (K.refl q) y) : Sec.{v, u} F.sumL q h :=
  fun s k => ⟨Base.constEl.{v, u} a s (K.trans k h), ⟨Base.constEl_el.{v, u} a s (K.trans k h)⟩, F.tr S g a h y hy s k⟩

/-- The injection of an element is an element of the sum. -/
theorem inj_el : el (coprod F) q h (inj S g a h y hy) :=
  fun s k => ⟨CFam.tr_el S g hy s k, fun t kt =>
    ⟨Base.Strict.el_rel (Bs := Base.const.{v, u} X (K := K)) (Base.constEl_el.{v, u} a t (K.trans kt (K.trans k h))),
      CFam.tr_tr S g hy s k t kt⟩⟩

/-- The injection respects the relation of elements. -/
theorem inj_rel (R : rel (F.cd a q h) (F.cd a q h) q (K.refl q) (K.refl q) y y') :
    rel (coprod F) (coprod F) q h h (inj S g a h y hy) (inj S g a h y' hy') :=
  coprod_rel_intro g (inj_el S g hy) (inj_el S g hy') (Loc.unit fun s k =>
    ⟨Base.Strict.el_rel (Bs := Base.const.{v, u} X (K := K)) (Base.constEl_el.{v, u} a s (K.trans k h)),
      CFam.tr_congr S g hy hy' R s k⟩)

/-- The injection is injective up to the relation. -/
theorem inj_inj (R : rel (coprod F) (coprod F) q h h (inj S g a h y hy) (inj S g a h y' hy')) :
    rel (F.cd a q h) (F.cd a q h) q (K.refl q) (K.refl q) y y' :=
  rel_loc _ _ q _ _ y y' (Loc.mono (fun s k D =>
    rel_trans _ (F.cd a s (K.trans k h)) _ (g.coh a q h s k) (eq_symm _ _ (g.coh a q h s k))
      (CFam.tr_rel S g hy s k)
      (rel_trans _ (F.cd a s (K.trans k h)) _ (ok_refl _ (g.ok a s _) s (K.refl s)) (eq_symm _ _ (g.coh a q h s k))
        D.2 (rel_symm _ _ (CFam.tr_rel S g hy' s k)))) (coprod_rel_diag R))

/-- The injections of two values are disjoint: two injections are related only where the values are equal on a
cover. -/
theorem inj_disjoint {b : X i} {y₂ : Sec.{v, u} (F.L b q h) q (K.refl q)} (hy₂ : el (F.cd b q h) q (K.refl q) y₂)
    (R : rel (coprod F) (coprod F) q h h (inj S g a h y hy) (inj S g b h y₂ hy₂)) : Loc q (fun _ _ => a = b) :=
  Loc.join (G := fun _ _ => a = b) (Loc.mono (fun s k D =>
    (Base.const_r_constEl.{v, u} a b s (K.trans k h) (K.trans k h)).1 D.1) (coprod_rel_diag R))

/-- Every element of the sum is, on a cover, related to an injection. -/
theorem coprod_locally_inj {z : Sec.{v, u} F.sumL q h} (hz : el (coprod F) q h z) :
    Loc q (fun s k => ∃ (b : X i) (y₁ : Sec.{v, u} (F.L b s (K.trans k h)) s (K.refl s))
      (hy₁ : el (F.cd b s (K.trans k h)) s (K.refl s) y₁),
      rel (coprod F) (coprod F) s (K.trans k h) (K.trans k h) (rs z k) (inj S g b (K.trans k h) y₁ hy₁)) := by
  have e0 : ∀ t (k k' : K.le t p), (Base.const.{v, u} X (K := K)).e (p := p) (p' := p) i i t k k' :=
    fun _ _ _ => Loc.unit fun _ _ => rfl
  refine Loc.mono (fun s k G => G.elim fun b A => ?_)
    (Base.const_locally_const.{v, u} q h (z q (K.refl q)).1 (z q (K.refl q)).2.1.down)
  have ds := (z s k).2.1.down
  have A' : (Base.const.{v, u} X (K := K)).r i i s (K.trans k h) (K.trans k h) (z s k).1
      (Base.constEl.{v, u} b s (K.trans k h)) :=
    (Base.const.{v, u} X (K := K)).rE (e0 s _ _) (e0 s _ _) ((hz q (K.refl q)).2 s k).1 A
  have cel := Base.constEl_el.{v, u} (X := X) b s (K.trans k h)
  have n := const_nr_of_sr ds cel (K.refl s) (K.refl s) A'
  have E : eq (F.br ((z s k).1 s (K.refl s))) (F.cd b s (K.trans k h)) s (K.refl s) (K.refl s) :=
    CFam.br_eq g g (CFam.Link.refl g s) _ (ds s (K.refl s)).1 _ (cel s (K.refl s)).1 s (K.refl s) (K.refl s)
      (K.refl s) n
  have ob := CFam.br_ok g _ (ds s (K.refl s)).1
  have hy₁ := coe_el S ob (g.ok b s _) E (hz s k).1
  refine ⟨b, coe S ob (g.ok b s _) E (z s k).2.2 (hz s k).1, hy₁, ?_⟩
  refine coprod_rel_intro g (el_mono (coprod F) hz s k) (inj_el S g hy₁) (Loc.unit fun t kt => ?_)
  have B := (hz s k).2 t kt
  have Et := coprod_coh g s _ (z s k).1 ds t kt (z t _).1 (z t _).2.1.down B.1
  exact ⟨(Base.const.{v, u} X (K := K)).rE (e0 t _ _) (e0 t _ _) B.1
      ((Base.const.{v, u} X (K := K)).r_mono A' t kt),
    rel_trans _ (F.br ((z s k).1 s (K.refl s))) _ (eq_symm _ _ Et)
      (eq_trans _ (F.cd b s (K.trans k h)) _ (eq_mono _ _ s _ _ E t kt) (g.coh b s _ t kt))
      (rel_symm _ _ B.2)
      (rel_trans _ (F.cd b s (K.trans k h)) _ (eq_mono _ _ s _ _ E t kt) (g.coh b s _ t kt)
        (rel_mono _ _ s _ _ _ _ (coe_rel S ob (g.ok b s _) E (hz s k).1) t kt)
        (CFam.tr_rel S g hy₁ t kt))⟩

end Inj

/-! ### Case analysis into a code of the universe -/

section Case

variable {Lc : ∀ q, K.le q p → Type (max v u)}

/-- The branches of a case analysis on the sum into a code `c`: for every value a map of the elements of the code
of the value, at every stage, into the elements of `c`, that respects the relation of elements across the stages.
The last field contains both that a branch respects the relation and that it commutes with restriction. -/
structure CCases (F : CFam.{v, u} X Bs₀ i p) (c : Cd (CBase.{v, u} X Bs₀) p Lc) where
  /-- The branch of a value at a stage. -/
  f : ∀ (a : X i) t (k : K.le t p) (y : Sec.{v, u} (F.L a t k) t (K.refl t)), el (F.cd a t k) t (K.refl t) y →
    Sec.{v, u} Lc t k
  f_el : ∀ a t k y hy, el c t k (f a t k y hy)
  f_rel : ∀ a t k y hy t' k' y' hy' u (ku : K.le u t) (ku' : K.le u t'),
    rel (F.cd a t k) (F.cd a t' k') u ku ku' (rs y ku) (rs y' ku') →
    rel c c u (K.trans ku k) (K.trans ku' k') (rs (f a t k y hy) ku) (rs (f a t' k' y' hy') ku')

variable {c : Cd (CBase.{v, u} X Bs₀) p Lc}

/-- The specification of the case analysis on a local element `τ` with an element `y` of its code: wherever `τ` is
the constant of a value, the result is related to the branch of that value at every element related to `y`. -/
def CCases.Spec (B : CCases F c) {s : K.P} {hs : K.le s p} (τ : LE.{v, u} (ConstL.{v, u} X i p) s hs)
    (y : Sec.{v, u} (F.brL τ) s (K.refl s)) (r : Sec.{v, u} Lc s hs) : Prop :=
  ∀ u (ku : K.le u s) (a : X i) (y₁ : Sec.{v, u} (F.L a u (K.trans ku hs)) u (K.refl u))
    (hy₁ : el (F.cd a u (K.trans ku hs)) u (K.refl u) y₁),
    LE.NR (ConstQ.{v, u} X i i) τ (.ret (fun _ _ => a) : LE.{v, u} (ConstL.{v, u} X i p) u (K.trans ku hs)) u ku
      (K.refl u) →
    rel (F.br τ) (F.cd a u (K.trans ku hs)) u ku (K.refl u) (rs y ku) y₁ →
    rel c c u (K.trans ku hs) (K.trans ku hs) (rs r ku) (B.f a u (K.trans ku hs) y₁ hy₁)

/-- A branch at two equal values, at a stage and at a later stage. -/
theorem CCases.leaf (B : CCases F c) {a₀ a : X i} (ea : a₀ = a) {s : K.P} {hs : K.le s p}
    {y : Sec.{v, u} (F.L a₀ s hs) s (K.refl s)} (hy : el (F.cd a₀ s hs) s (K.refl s) y) {u : K.P} (ku : K.le u s)
    {y₁ : Sec.{v, u} (F.L a u (K.trans ku hs)) u (K.refl u)} (hy₁ : el (F.cd a u (K.trans ku hs)) u (K.refl u) y₁)
    (R : rel (F.cd a₀ s hs) (F.cd a u (K.trans ku hs)) u ku (K.refl u) (rs y ku) y₁) :
    rel c c u (K.trans ku hs) (K.trans ku hs) (rs (B.f a₀ s hs y hy) ku) (B.f a u (K.trans ku hs) y₁ hy₁) := by
  cases ea
  exact B.f_rel a₀ s hs y hy u _ y₁ hy₁ u ku (K.refl u) R

/-- The branch of the value of a leaf satisfies the specification. -/
theorem CCases.spec_ret (B : CCases F c) {s : K.P} {hs : K.le s p} (x : Sec.{v, u} (ConstL.{v, u} X i p) s hs)
    (e : ConstE.{v, u} X i s hs x) (y : Sec.{v, u} (F.L (x s (K.refl s)) s hs) s (K.refl s))
    (hy : el (F.cd (x s (K.refl s)) s hs) s (K.refl s) y) :
    B.Spec (.ret x) y (B.f (x s (K.refl s)) s hs y hy) :=
  fun u ku _ _ hy₁ n R => rel_loc c c u _ _ _ _ (Loc.mono (fun w kw G => G.elim fun ei A =>
    rel_mono c c u _ _ _ _ (B.leaf ((e w _).symm.trans ((constTp_self ei).1 A)) hy ku hy₁ R) w kw) n)

variable (S : Base.Amalg (CBase.{v, u} X Bs₀)) (g : F.Good) (oc : Ok c) (B : CCases F c)

include S g oc in
/-- Two results that satisfy the specification, at related local elements and related elements of their codes, are
related: the local elements are constants on a cover. -/
theorem CCases.resp {s : K.P} {hs : K.le s p} (τ : LE.{v, u} (ConstL.{v, u} X i p) s hs)
    (e : LE.elN (ConstE.{v, u} X i) (ConstQ.{v, u} X i i) τ) {s' : K.P} {hs' : K.le s' p}
    (τ' : LE.{v, u} (ConstL.{v, u} X i p) s' hs') (e' : LE.elN (ConstE.{v, u} X i) (ConstQ.{v, u} X i i) τ')
    {y : Sec.{v, u} (F.brL τ) s (K.refl s)} {y' : Sec.{v, u} (F.brL τ') s' (K.refl s')}
    (hy : el (F.br τ) s (K.refl s) y) {r : Sec.{v, u} Lc s hs} {r' : Sec.{v, u} Lc s' hs'} (sp : B.Spec τ y r)
    (sp' : B.Spec τ' y' r') {t : K.P} (kt : K.le t s) (kt' : K.le t s')
    (N : LE.NR (ConstQ.{v, u} X i i) τ τ' t kt kt') (R : rel (F.br τ) (F.br τ') t kt kt' (rs y kt) (rs y' kt')) :
    rel c c t (K.trans kt hs) (K.trans kt' hs') (rs r kt) (rs r' kt') := by
  refine rel_loc c c t _ _ _ _ (Loc.mono (fun u ku G => G.elim fun a n => ?_) (Loc.res (elN_const τ e) t kt))
  have E : eq (F.br τ) (F.cd a u (K.trans (K.trans ku kt) hs)) u (K.trans ku kt) (K.refl u) :=
    CFam.br_eq g g (CFam.Link.refl g u) τ e
      (.ret (fun _ _ => a) : LE.{v, u} (ConstL.{v, u} X i p) u (K.trans (K.trans ku kt) hs)) (fun _ _ => rfl) u
      (K.trans ku kt) (K.refl u) (K.refl u) n
  have ob := CFam.br_ok g τ e
  have hyu := el_mono _ hy u (K.trans ku kt)
  have E' : eq (F.br τ') (F.br τ) u (K.trans ku kt') (K.trans ku kt) :=
    eq_symm _ _ (eq_mono _ _ t kt kt' (CFam.br_eq g g (CFam.Link.refl g t) τ e τ' e' t kt kt' (K.refl t) N) u ku)
  have n' : LE.NR (ConstQ.{v, u} X i i) τ'
      (.ret (fun _ _ => a) : LE.{v, u} (ConstL.{v, u} X i p) u (K.trans (K.trans ku kt') hs')) u (K.trans ku kt')
      (K.refl u) :=
    constNR_trans (ConstQ.nr_symm (LE.NR_mono _ _ N u ku)) n
  have h1 := sp u (K.trans ku kt) a _ (coe_el S ob (g.ok a u _) E hyu) n (coe_rel S ob (g.ok a u _) E hyu)
  have h2 := sp' u (K.trans ku kt') a _ (coe_el S ob (g.ok a u _) E hyu) n'
    (rel_trans _ (F.br τ) _ E' E (rel_symm _ _ (rel_mono _ _ t kt kt' _ _ R u ku))
      (coe_rel S ob (g.ok a u _) E hyu))
  exact rel_trans c c c (ok_refl c oc u _) (ok_refl c oc u _) h1 (rel_symm _ _ h2)

include S g oc in
/-- An amalgamation of results that satisfy the specification for the components of a gluing satisfies the
specification for the gluing. -/
theorem CCases.spec_gn {s : K.P} {hs : K.le s p} (C : Cover K s)
    (c' : ∀ u (k : K.le u s), C.C u k → LE.{v, u} (ConstL.{v, u} X i p) u (K.trans k hs))
    (e : LE.elN (ConstE.{v, u} X i) (ConstQ.{v, u} X i i) (.gn C c' : LE.{v, u} (ConstL.{v, u} X i p) s hs))
    (y : Sec.{v, u} (F.brL (.gn C c' : LE.{v, u} (ConstL.{v, u} X i p) s hs)) s (K.refl s))
    (hy : el (F.br (.gn C c' : LE.{v, u} (ConstL.{v, u} X i p) s hs)) s (K.refl s) y)
    (rc : ∀ u (k : K.le u s), C.C u k → Sec.{v, u} Lc u (K.trans k hs))
    (spc : ∀ u k m, B.Spec (c' u k m) (y u k m) (rc u k m)) (r : Sec.{v, u} Lc s hs)
    (gs : ∀ u k m, rel c c u (K.trans k hs) (K.trans k hs) (rc u k m) (rs r k)) :
    B.Spec (.gn C c') y r := by
  intro u ku a y₁ hy₁ n R
  have og : Ok (Cd.glue C (fun t kt m => F.br (c' t kt m))) :=
    CFam.br_ok g (.gn C c' : LE.{v, u} (ConstL.{v, u} X i p) s hs) e
  have Eg : eq (Cd.glue C (fun t kt m => F.br (c' t kt m))) (F.cd a u (K.trans ku hs)) u ku (K.refl u) :=
    CFam.br_eq g g (CFam.Link.refl g u) (.gn C c' : LE.{v, u} (ConstL.{v, u} X i p) s hs) e
      (.ret (fun _ _ => a) : LE.{v, u} (ConstL.{v, u} X i p) u (K.trans ku hs)) (fun _ _ => rfl) u ku (K.refl u)
      (K.refl u) n
  refine rel_loc c c u _ _ _ _ (Loc.of_cover_all (Cover.res ku C) (Loc.mono (fun w kw G m => ?_) n))
  have nw : LE.NR (ConstQ.{v, u} X i i) (c' w (K.trans kw ku) m)
      (.ret (fun _ _ => a) : LE.{v, u} (ConstL.{v, u} X i p) w (K.trans (K.trans kw ku) hs)) w (K.refl w)
      (K.refl w) :=
    ConstQ.nr_ret_const (K.refl w) (G m)
  have hyw := CFam.tr_el S g hy₁ w kw
  have Ew := eq_mono _ _ u _ _ Eg w kw
  have R2 : rel (F.br (c' w (K.trans kw ku) m)) (F.cd a w (K.trans kw (K.trans ku hs))) w (K.refl w) (K.refl w)
      (y w (K.trans kw ku) m) (F.tr S g a (K.trans ku hs) y₁ hy₁ w kw) :=
    rel_trans _ (Cd.glue C (fun t kt m => F.br (c' t kt m))) _ (glue_amalg og w (K.trans kw ku) m)
      (eq_trans _ (F.cd a u (K.trans ku hs)) _ Ew (g.coh a u _ w kw))
      (rel_glue_member og hy w (K.trans kw ku) m)
      (rel_trans _ (F.cd a u (K.trans ku hs)) _ Ew (g.coh a u _ w kw) (rel_mono _ _ u _ _ _ _ R w kw)
        (CFam.tr_rel S g hy₁ w kw))
  have s1 := spc w (K.trans kw ku) m w (K.refl w) a _ hyw nw R2
  have s2 := gs w (K.trans kw ku) m
  have s3 := B.f_rel a u _ y₁ hy₁ w _ _ hyw w kw (K.refl w) (CFam.tr_rel S g hy₁ w kw)
  exact rel_trans c c c (ok_refl c oc w _) (ok_refl c oc w _) (rel_symm _ _ s2)
    (rel_trans c c c (ok_refl c oc w _) (ok_refl c oc w _) s1 (rel_symm _ _ s3))

/-- The case analysis on a local element that is an element, with an element of its code, by recursion: a leaf goes
to the branch of its value, a gluing to the amalgamation in `c` of the results of its components. -/
def CCases.caseN : {s : K.P} → {hs : K.le s p} → (τ : LE.{v, u} (ConstL.{v, u} X i p) s hs) →
    LE.elN (ConstE.{v, u} X i) (ConstQ.{v, u} X i i) τ → (y : Sec.{v, u} (F.brL τ) s (K.refl s)) →
    el (F.br τ) s (K.refl s) y → {r : Sec.{v, u} Lc s hs // el c s hs r ∧ B.Spec τ y r}
  | s, hs, .ret x, e, y, hy => ⟨B.f (x s (K.refl s)) s hs y hy, B.f_el _ s hs y hy, B.spec_ret x e y hy⟩
  | s, hs, .gn C c', e, y, hy =>
    let G := elGl S oc s hs C (fun u k m => (caseN (c' u k m) (e.1 u k m) (y u k m) ((hy u k).1 m)).1)
      (fun u k m => (caseN (c' u k m) (e.1 u k m) (y u k m) ((hy u k).1 m)).2.1)
      (fun u k m t kt m' => B.resp S g oc (c' u k m) (e.1 u k m) (c' t (K.trans kt k) m') (e.1 t _ m')
        ((hy u k).1 m) (caseN (c' u k m) (e.1 u k m) (y u k m) ((hy u k).1 m)).2.2
        (caseN (c' t (K.trans kt k) m') (e.1 t _ m') (y t (K.trans kt k) m') ((hy t (K.trans kt k)).1 m')).2.2
        kt (K.refl t) (e.2 u k m t kt m') ((hy u k).2 t kt m m'))
    ⟨G.1, G.2.1, B.spec_gn S g oc C c' e y hy _
      (fun u k m => (caseN (c' u k m) (e.1 u k m) (y u k m) ((hy u k).1 m)).2.2) G.1 G.2.2⟩

variable {q : K.P} {h : K.le q p}

/-- Case analysis on the sum: the case analysis on the tree at the stage of the element. -/
def ccase (z : Sec.{v, u} F.sumL q h) (hz : el (coprod F) q h z) : Sec.{v, u} Lc q h :=
  (B.caseN S g oc ((z q (K.refl q)).1 q (K.refl q)) ((z q (K.refl q)).2.1.down q (K.refl q)).1 (z q (K.refl q)).2.2
    (hz q (K.refl q)).1).1

variable {z z' : Sec.{v, u} F.sumL q h} (hz : el (coprod F) q h z) (hz' : el (coprod F) q h z')

/-- Case analysis gives an element of the code. -/
theorem ccase_el : el c q h (ccase S g oc B z hz) :=
  (B.caseN S g oc ((z q (K.refl q)).1 q (K.refl q)) ((z q (K.refl q)).2.1.down q (K.refl q)).1 (z q (K.refl q)).2.2
    (hz q (K.refl q)).1).2.1

/-- The result of the case analysis satisfies the specification. -/
theorem ccase_spec : B.Spec ((z q (K.refl q)).1 q (K.refl q)) (z q (K.refl q)).2.2 (ccase S g oc B z hz) :=
  (B.caseN S g oc ((z q (K.refl q)).1 q (K.refl q)) ((z q (K.refl q)).2.1.down q (K.refl q)).1 (z q (K.refl q)).2.2
    (hz q (K.refl q)).1).2.2

/-- Case analysis respects the relation of elements. -/
theorem ccase_rel (R : rel (coprod F) (coprod F) q h h z z') :
    rel c c q h h (ccase S g oc B z hz) (ccase S g oc B z' hz') := by
  have e0 : ∀ t (k k' : K.le t p), (Base.const.{v, u} X (K := K)).e (p := p) (p' := p) i i t k k' :=
    fun _ _ _ => Loc.unit fun _ _ => rfl
  refine rel_loc c c q h h _ _ (Loc.mono (fun s k D => ?_) (coprod_rel_diag R))
  have A := (hz q (K.refl q)).2 s k
  have A' := (hz' q (K.refl q)).2 s k
  have d := (z q (K.refl q)).2.1.down
  have d' := (z' q (K.refl q)).2.1.down
  have ds := (z s k).2.1.down
  have ds' := (z' s k).2.1.down
  have r1 := (Base.const.{v, u} X (K := K)).rT (e0 s _ _) (e0 s _ _)
    ((Base.const.{v, u} X (K := K)).rT (e0 s _ _) (e0 s _ _) A.1 D.1) ((Base.const.{v, u} X (K := K)).r_symm A'.1)
  have N := const_nr_of_sr d d' k k r1
  have E1 := coprod_coh g q _ (z q (K.refl q)).1 d s k (z s k).1 ds A.1
  have E2 := coprod_coh g s _ (z s k).1 ds s (K.refl s) (z' s k).1 ds' D.1
  have E3 := coprod_coh g q _ (z' q (K.refl q)).1 d' s k (z' s k).1 ds' A'.1
  exact B.resp S g oc _ (d q (K.refl q)).1 _ (d' q (K.refl q)).1 (hz q (K.refl q)).1 (ccase_spec S g oc B hz)
    (ccase_spec S g oc B hz') k k N
    (rel_trans _ _ _ E1 (eq_trans _ _ _ E2 (eq_symm _ _ E3)) A.2
      (rel_trans _ _ _ E2 (eq_symm _ _ E3) D.2 (rel_symm _ _ A'.2)))

/-- Case analysis commutes with restriction, up to the relation of the code. -/
theorem ccase_res (s : K.P) (k : K.le s q) :
    rel c c s (K.trans k h) (K.trans k h) (rs (ccase S g oc B z hz) k)
      (ccase S g oc B (rs z k) (el_mono (coprod F) hz s k)) :=
  B.resp S g oc _ ((z q (K.refl q)).2.1.down q (K.refl q)).1 _ ((z s k).2.1.down s (K.refl s)).1
    (hz q (K.refl q)).1 (ccase_spec S g oc B hz) (ccase_spec S g oc B (el_mono (coprod F) hz s k)) k (K.refl s)
    (const_nr_of_sr (z q (K.refl q)).2.1.down (z s k).2.1.down k (K.refl s) ((hz q (K.refl q)).2 s k).1)
    ((hz q (K.refl q)).2 s k).2

/-- The computation rule: case analysis on an injection is the branch of the value. -/
theorem ccase_inj (a : X i) {y : Sec.{v, u} (F.L a q h) q (K.refl q)} (hy : el (F.cd a q h) q (K.refl q) y) :
    rel c c q h h (ccase S g oc B (inj S g a h y hy) (inj_el S g hy)) (B.f a q h y hy) :=
  ccase_spec S g oc B (inj_el S g hy) q (K.refl q) a y hy (Loc.unit fun _ _ => ⟨rfl, rfl⟩)
    (rel_symm _ _ (CFam.tr_rel S g hy q (K.refl q)))

end Case

end Coprod

/-! ## The sum of two codes -/

section Sum

/-- The family of types of the sheaf of booleans. -/
abbrev XB.{w} : PUnit.{w + 1} → Type w :=
  fun _ => ULift.{w} Bool

variable {Bs₀ : Base.{v, u} K} [Base.Strict Bs₀] {p p' : K.P}
  {La La' : ∀ q, K.le q p → ∀ s, K.le s q → Type (max v u)}
  {a : ∀ q (h : K.le q p), Cd (CBase.{v, u} XB.{max v u} Bs₀) q (La q h)}
  {a' : ∀ q (h : K.le q p), Cd (CBase.{v, u} XB.{max v u} Bs₀) q (La' q h)}

/-- The family of two codes over the booleans: the first at `true`, the second at `false`. Each is given at every
stage below `p`. -/
def _root_.Sheaf.Glue.CFam.two (a : ∀ q (h : K.le q p), Cd (CBase.{v, u} XB.{max v u} Bs₀) q (La q h))
    (a' : ∀ q (h : K.le q p), Cd (CBase.{v, u} XB.{max v u} Bs₀) q (La' q h)) :
    CFam.{v, u} XB.{max v u} Bs₀ PUnit.unit p where
  L := fun b => match b with
    | ⟨true⟩ => La
    | ⟨false⟩ => La'
  cd := fun b => match b with
    | ⟨true⟩ => a
    | ⟨false⟩ => a'

/-- The family of two codes is a family of codes of the universe when both are codes of the universe at every stage
and equal to their codes at the later stages. -/
theorem _root_.Sheaf.Glue.CFam.two_good (oa : ∀ q h, Ok (a q h))
    (ca : ∀ q (h : K.le q p) s (k : K.le s q), eq (a q h) (a s (K.trans k h)) s k (K.refl s))
    (oa' : ∀ q h, Ok (a' q h))
    (ca' : ∀ q (h : K.le q p) s (k : K.le s q), eq (a' q h) (a' s (K.trans k h)) s k (K.refl s)) :
    (CFam.two a a').Good :=
  ⟨fun b => match b with
    | ⟨true⟩ => oa
    | ⟨false⟩ => oa',
   fun b => match b with
    | ⟨true⟩ => ca
    | ⟨false⟩ => ca'⟩

/-- The sum of two codes, derived: the dependent sum over the sheaf of booleans of the family that is the first
code at `true`, the second at `false`, and the glued code at a gluing of booleans. -/
abbrev sumc (a : ∀ q (h : K.le q p), Cd (CBase.{v, u} XB.{max v u} Bs₀) q (La q h))
    (a' : ∀ q (h : K.le q p), Cd (CBase.{v, u} XB.{max v u} Bs₀) q (La' q h)) :
    Cd (CBase.{v, u} XB.{max v u} Bs₀) p (CFam.two a a').sumL :=
  coprod (CFam.two a a')

/-- The sum of two codes of the universe is a code of the universe. -/
theorem sumc_ok (G : (CFam.two a a').Good) : Ok (sumc a a') :=
  coprod_ok G

/-- The sum former respects the equality of codes. -/
theorem sumc_congr (S : Base.Amalg (CBase.{v, u} XB.{max v u} Bs₀))
    {Lb Lb' : ∀ q, K.le q p' → ∀ s, K.le s q → Type (max v u)}
    {b : ∀ q (h : K.le q p'), Cd (CBase.{v, u} XB.{max v u} Bs₀) q (Lb q h)}
    {b' : ∀ q (h : K.le q p'), Cd (CBase.{v, u} XB.{max v u} Bs₀) q (Lb' q h)} (G : (CFam.two a a').Good)
    (G' : (CFam.two b b').Good) {q : K.P} {h : K.le q p} {h' : K.le q p'}
    (E : ∀ u (k : K.le u p) (k' : K.le u p'), K.le u q → eq (a u k) (b u k') u (K.refl u) (K.refl u))
    (E' : ∀ u (k : K.le u p) (k' : K.le u p'), K.le u q → eq (a' u k) (b' u k') u (K.refl u) (K.refl u)) :
    eq (sumc a a') (sumc b b') q h h' :=
  coprod_congr S G G' (fun v => match v with
    | ⟨true⟩ => E
    | ⟨false⟩ => E')

variable (S : Base.Amalg (CBase.{v, u} XB.{max v u} Bs₀)) (G : (CFam.two a a').Good) {q : K.P} {h : K.le q p}

variable (h) in
/-- The first injection. -/
def inl (y : Sec.{v, u} (La q h) q (K.refl q)) (hy : el (a q h) q (K.refl q) y) :
    Sec.{v, u} (CFam.two a a').sumL q h :=
  inj S G ⟨true⟩ h y hy

variable (h) in
/-- The second injection. -/
def inr (y : Sec.{v, u} (La' q h) q (K.refl q)) (hy : el (a' q h) q (K.refl q) y) :
    Sec.{v, u} (CFam.two a a').sumL q h :=
  inj S G ⟨false⟩ h y hy

variable {y y₁ : Sec.{v, u} (La q h) q (K.refl q)} {y' y₁' : Sec.{v, u} (La' q h) q (K.refl q)}
  (hy : el (a q h) q (K.refl q) y) (hy₁ : el (a q h) q (K.refl q) y₁) (hy' : el (a' q h) q (K.refl q) y')
  (hy₁' : el (a' q h) q (K.refl q) y₁')

/-- The first injection of an element is an element of the sum. -/
theorem inl_el : el (sumc a a') q h (inl S G h y hy) :=
  inj_el S G (a := ULift.up true) hy

/-- The second injection of an element is an element of the sum. -/
theorem inr_el : el (sumc a a') q h (inr S G h y' hy') :=
  inj_el S G (a := ULift.up false) hy'

/-- The first injection respects the relation of elements. -/
theorem inl_rel (R : rel (a q h) (a q h) q (K.refl q) (K.refl q) y y₁) :
    rel (sumc a a') (sumc a a') q h h (inl S G h y hy) (inl S G h y₁ hy₁) :=
  inj_rel S G (a := ULift.up true) hy hy₁ R

/-- The second injection respects the relation of elements. -/
theorem inr_rel (R : rel (a' q h) (a' q h) q (K.refl q) (K.refl q) y' y₁') :
    rel (sumc a a') (sumc a a') q h h (inr S G h y' hy') (inr S G h y₁' hy₁') :=
  inj_rel S G (a := ULift.up false) hy' hy₁' R

/-- The first injection is injective up to the relation. -/
theorem inl_inj (R : rel (sumc a a') (sumc a a') q h h (inl S G h y hy) (inl S G h y₁ hy₁)) :
    rel (a q h) (a q h) q (K.refl q) (K.refl q) y y₁ :=
  inj_inj S G (a := ULift.up true) hy hy₁ R

/-- The second injection is injective up to the relation. -/
theorem inr_inj (R : rel (sumc a a') (sumc a a') q h h (inr S G h y' hy') (inr S G h y₁' hy₁')) :
    rel (a' q h) (a' q h) q (K.refl q) (K.refl q) y' y₁' :=
  inj_inj S G (a := ULift.up false) hy' hy₁' R

/-- The injections are disjoint: a first injection and a second injection are related only where the empty sieve
covers. -/
theorem inl_inr_disjoint (R : rel (sumc a a') (sumc a a') q h h (inl S G h y hy) (inr S G h y' hy')) : Bot q :=
  Loc.mono (fun _ _ e => Bool.noConfusion (congrArg ULift.down e))
    (inj_disjoint S G (a := ULift.up true) (b := ULift.up false) hy hy' R)

/-- Every element of the sum is, on a cover, related to a first injection or to a second injection. -/
theorem sumc_locally {z : Sec.{v, u} (CFam.two a a').sumL q h} (hz : el (sumc a a') q h z) :
    Loc q (fun s k =>
      (∃ (y : Sec.{v, u} (La s (K.trans k h)) s (K.refl s)) (hy : el (a s (K.trans k h)) s (K.refl s) y),
        rel (sumc a a') (sumc a a') s (K.trans k h) (K.trans k h) (rs z k) (inl S G (K.trans k h) y hy)) ∨
      (∃ (y : Sec.{v, u} (La' s (K.trans k h)) s (K.refl s)) (hy : el (a' s (K.trans k h)) s (K.refl s) y),
        rel (sumc a a') (sumc a a') s (K.trans k h) (K.trans k h) (rs z k) (inr S G (K.trans k h) y hy))) :=
  Loc.mono (fun _ _ H => H.elim fun b => match b with
    | ⟨true⟩ => fun H' => Or.inl H'
    | ⟨false⟩ => fun H' => Or.inr H') (coprod_locally_inj S G hz)

/-! ### Case analysis on the sum of two codes -/

variable {Lc : ∀ q, K.le q p → Type (max v u)} {c : Cd (CBase.{v, u} XB.{max v u} Bs₀) p Lc}

/-- The branches of the case analysis on the sum of two codes, from a branch for each summand. -/
def CCases.two
    (f : ∀ t (k : K.le t p) (y : Sec.{v, u} (La t k) t (K.refl t)), el (a t k) t (K.refl t) y → Sec.{v, u} Lc t k)
    (f_el : ∀ t k y hy, el c t k (f t k y hy))
    (f_rel : ∀ t k y hy t' k' y' hy' u (ku : K.le u t) (ku' : K.le u t'),
      rel (a t k) (a t' k') u ku ku' (rs y ku) (rs y' ku') →
      rel c c u (K.trans ku k) (K.trans ku' k') (rs (f t k y hy) ku) (rs (f t' k' y' hy') ku'))
    (f' : ∀ t (k : K.le t p) (y : Sec.{v, u} (La' t k) t (K.refl t)), el (a' t k) t (K.refl t) y →
      Sec.{v, u} Lc t k)
    (f'_el : ∀ t k y hy, el c t k (f' t k y hy))
    (f'_rel : ∀ t k y hy t' k' y' hy' u (ku : K.le u t) (ku' : K.le u t'),
      rel (a' t k) (a' t' k') u ku ku' (rs y ku) (rs y' ku') →
      rel c c u (K.trans ku k) (K.trans ku' k') (rs (f' t k y hy) ku) (rs (f' t' k' y' hy') ku')) :
    CCases (CFam.two a a') c where
  f := fun b => match b with
    | ⟨true⟩ => f
    | ⟨false⟩ => f'
  f_el := fun b => match b with
    | ⟨true⟩ => f_el
    | ⟨false⟩ => f'_el
  f_rel := fun b => match b with
    | ⟨true⟩ => f_rel
    | ⟨false⟩ => f'_rel

variable (oc : Ok c) (B : CCases (CFam.two a a') c)

/-- Case analysis on the sum of two codes. -/
def sumCase (z : Sec.{v, u} (CFam.two a a').sumL q h) (hz : el (sumc a a') q h z) : Sec.{v, u} Lc q h :=
  ccase S G oc B z hz

variable {z z' : Sec.{v, u} (CFam.two a a').sumL q h} (hz : el (sumc a a') q h z) (hz' : el (sumc a a') q h z')

/-- Case analysis gives an element of the code. -/
theorem sumCase_el : el c q h (sumCase S G oc B z hz) :=
  ccase_el S G oc B hz

/-- Case analysis respects the relation of elements. -/
theorem sumCase_rel (R : rel (sumc a a') (sumc a a') q h h z z') :
    rel c c q h h (sumCase S G oc B z hz) (sumCase S G oc B z' hz') :=
  ccase_rel S G oc B hz hz' R

/-- Case analysis commutes with restriction, up to the relation of the code. -/
theorem sumCase_res (s : K.P) (k : K.le s q) :
    rel c c s (K.trans k h) (K.trans k h) (rs (sumCase S G oc B z hz) k)
      (sumCase S G oc B (rs z k) (el_mono (sumc a a') hz s k)) :=
  ccase_res S G oc B hz s k

/-- The first computation rule: case analysis on a first injection is the first branch. -/
theorem sumCase_inl :
    rel c c q h h (sumCase S G oc B (inl S G h y hy) (inl_el S G hy)) (B.f ⟨true⟩ q h y hy) :=
  ccase_inj S G oc B (ULift.up true) hy

/-- The second computation rule: case analysis on a second injection is the second branch. -/
theorem sumCase_inr :
    rel c c q h h (sumCase S G oc B (inr S G h y' hy') (inr_el S G hy')) (B.f ⟨false⟩ q h y' hy') :=
  ccase_inj S G oc B (ULift.up false) hy'

/-- An instance: the sum of the booleans and the propositions is a code of the universe with the booleans and the
propositions. -/
theorem sumc_bool_omega_ok (p : K.P) :
    Ok (sumc (Bs₀ := Base.sum Base.omega.{v, u} Base.single.{v, u}) (p := p) (fun q _ => boolc.{v, u} q)
      (fun q _ => omegac.{v, u} q)) :=
  sumc_ok (CFam.two_good (fun q _ => boolc_ok q) (fun _ _ _ _ => Loc.unit fun _ _ => rfl)
    (fun q _ => omegac_ok q) (fun _ _ _ _ => trivial))

end Sum

end Cd

end Sheaf.Glue
