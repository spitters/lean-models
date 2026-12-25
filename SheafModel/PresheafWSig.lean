/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PresheafFamily
import Sheaf.PresheafUniverseWIso

/-!
# Signatures of indexed W-types as a context of presheaves

A signature of an indexed W-type (`WSig`) at a stage `p` gives data at every stage below `p`. The context `sigCtx` has
as elements at a stage `s` the signatures at any stage `p` with `s ≤ p` (`SigPt`); two of them are related when the
signatures agree at all the stages below the later one (`SigSpan`). The chosen restriction keeps the signature and
composes the arrow, so no restriction of signatures is needed.

* `SigSpan`: the relation, with `SigSpan.refl`, `SigSpan.symm`, `SigSpan.trans`, `SigSpan.mono`; the relation
  `WSig.Along` of `SheafModel.FullModel` is an instance (`SigSpan.ofAlong`).
* `sigI`, `sigA`, `sigB`, `sigSrc`: the indices, the shapes, the positions and the index of the subtree at a position,
  as terms of the universe of presheaves over `sigCtx` and its extensions. Their values are the data of the signature
  at the arrow, with no cast.
* `wCode`: the code of the indexed W-type at an element of the context and an index, the value of `Sheaf.Tm.codeW`.
* `wFam`: the Kripke family of the trees of a signature; `wFam_along`: it respects related signatures.
-/

set_option autoImplicit false

universe u v

namespace SheafModel

open Sheaf Sheaf.Code
open Sheaf.Setoid (CodedSetoid CodedSetoid.carrier CodedSetoid.code)

/-! ## Signatures that agree below a stage -/

section Generic

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, v} K}

theorem ceSymm {p : K.P} {ℓ : Nat} {A B : (C.S p).U ℓ} (e : (C.S p).CodeEq A B) : (C.S p).CodeEq B A :=
  ((C.S p).codeEq_equiv ℓ).symm e

theorem ceTrans {p : K.P} {ℓ : Nat} {A B E : (C.S p).U ℓ} (e : (C.S p).CodeEq A B) (e' : (C.S p).CodeEq B E) :
    (C.S p).CodeEq A E :=
  ((C.S p).codeEq_equiv ℓ).trans e e'

/-- Related elements at a stage are related along the identity arrow. -/
theorem ElAlong.of_related {p : K.P} {ℓ : Nat} {A B : (C.S p).U ℓ} {x : (C.S p).El A} {y : (C.S p).El B}
    (r : Related (C.S p) x y) : ElAlong C (K.refl p) x y :=
  Related.trans (C.resEl_refl_related x) r

/-- Codes related along the identity arrow are equal. -/
theorem CodeAlong.codeEq {p : K.P} {ℓ : Nat} {A B : (C.S p).U ℓ} (e : CodeAlong C (K.refl p) A B) :
    (C.S p).CodeEq A B :=
  ceTrans (ceSymm (C.resU_refl A)) e

/-- Elements related along the identity arrow are related. -/
theorem ElAlong.related {p : K.P} {ℓ : Nat} {A B : (C.S p).U ℓ} {x : (C.S p).El A} {y : (C.S p).El B}
    (r : ElAlong C (K.refl p) x y) : Related (C.S p) x y :=
  Related.trans (Related.symm (C.resEl_refl_related x)) r

namespace WSig

variable {p : K.P} {ℓI ℓA ℓB : Nat} (D : WSig C p ℓI ℓA ℓB)

/-- The positions of related shapes at a stage are equal codes. -/
theorem B_rel {q : K.P} (h : K.le q p) {i i' : (C.S q).El (C.resU h D.I)} {a : (C.S q).El (D.A.fam h i)}
    {a' : (C.S q).El (D.A.fam h i')} (ri : Related (C.S q) i i') (ra : Related (C.S q) a a') :
    (C.S q).CodeEq (D.B h i a) (D.B h i' a') :=
  ceTrans (ceSymm (C.resU_refl _))
    (D.B_coh h (K.refl q) i a i' a' (ElAlong.of_related ri) (ElAlong.of_related ra))

/-- The indices of the subtrees at related positions at a stage are related. -/
theorem src_rel {q : K.P} (h : K.le q p) {i i' : (C.S q).El (C.resU h D.I)} {a : (C.S q).El (D.A.fam h i)}
    {a' : (C.S q).El (D.A.fam h i')} {b : (C.S q).El (D.B h i a)} {b' : (C.S q).El (D.B h i' a')}
    (ri : Related (C.S q) i i') (ra : Related (C.S q) a a') (rb : Related (C.S q) b b') :
    Related (C.S q) (D.src h i a b) (D.src h i' a' b') :=
  Related.trans (Related.symm (C.resEl_refl_related _))
    (D.src_coh h (K.refl q) i a b i' a' b' (ElAlong.of_related ri) (ElAlong.of_related ra)
      (ElAlong.of_related rb))

end WSig

/-- **Two signatures agree below a stage** `t`: a signature `D` at `p` and a signature `D'` at `p'`, with `t ≤ p`
and `t ≤ p'`, have equal codes of indices at every stage below `t`, equal codes of shapes at related indices, equal
codes of positions at related shapes, and related indices of subtrees at related positions. -/
def SigSpan {p p' t : K.P} {ℓI ℓA ℓB : Nat} (h₀ : K.le t p) (h₁ : K.le t p') (D : WSig C p ℓI ℓA ℓB)
    (D' : WSig C p' ℓI ℓA ℓB) : Prop :=
  (∀ {r : K.P} (k : K.le r t), (C.S r).CodeEq (C.resU (K.trans k h₀) D.I) (C.resU (K.trans k h₁) D'.I)) ∧
  (∀ {r : K.P} (k : K.le r t) (i : (C.S r).El (C.resU (K.trans k h₀) D.I))
    (i' : (C.S r).El (C.resU (K.trans k h₁) D'.I)), Related (C.S r) i i' →
    (C.S r).CodeEq (D.A.fam (K.trans k h₀) i) (D'.A.fam (K.trans k h₁) i')) ∧
  (∀ {r : K.P} (k : K.le r t) (i : (C.S r).El (C.resU (K.trans k h₀) D.I))
    (a : (C.S r).El (D.A.fam (K.trans k h₀) i)) (i' : (C.S r).El (C.resU (K.trans k h₁) D'.I))
    (a' : (C.S r).El (D'.A.fam (K.trans k h₁) i')), Related (C.S r) i i' → Related (C.S r) a a' →
    (C.S r).CodeEq (D.B (K.trans k h₀) i a) (D'.B (K.trans k h₁) i' a')) ∧
  (∀ {r : K.P} (k : K.le r t) (i : (C.S r).El (C.resU (K.trans k h₀) D.I))
    (a : (C.S r).El (D.A.fam (K.trans k h₀) i)) (b : (C.S r).El (D.B (K.trans k h₀) i a))
    (i' : (C.S r).El (C.resU (K.trans k h₁) D'.I)) (a' : (C.S r).El (D'.A.fam (K.trans k h₁) i'))
    (b' : (C.S r).El (D'.B (K.trans k h₁) i' a')), Related (C.S r) i i' → Related (C.S r) a a' →
    Related (C.S r) b b' → Related (C.S r) (D.src (K.trans k h₀) i a b) (D'.src (K.trans k h₁) i' a' b'))

namespace SigSpan

variable {p p' p'' t : K.P} {ℓI ℓA ℓB : Nat} {D : WSig C p ℓI ℓA ℓB} {D' : WSig C p' ℓI ℓA ℓB}
  {D'' : WSig C p'' ℓI ℓA ℓB}

theorem refl (h₀ h₁ : K.le t p) (D : WSig C p ℓI ℓA ℓB) : SigSpan h₀ h₁ D D :=
  ⟨fun _ => (C.S _).codeEq_refl _, fun _ _ _ r => D.A.resp_related _ _ r,
    fun _ _ _ _ _ ri ra => D.B_rel _ ri ra, fun _ _ _ _ _ _ _ ri ra rb => D.src_rel _ ri ra rb⟩

theorem symm {h₀ : K.le t p} {h₁ : K.le t p'} (H : SigSpan h₀ h₁ D D') : SigSpan h₁ h₀ D' D :=
  ⟨fun k => ceSymm (H.1 k), fun k i i' r => ceSymm (H.2.1 k i' i (Related.symm r)),
    fun k i a i' a' ri ra => ceSymm (H.2.2.1 k i' a' i a (Related.symm ri) (Related.symm ra)),
    fun k i a b i' a' b' ri ra rb =>
      Related.symm (H.2.2.2 k i' a' b' i a b (Related.symm ri) (Related.symm ra) (Related.symm rb))⟩

theorem trans {h₀ : K.le t p} {h₁ : K.le t p'} {h₂ : K.le t p''} (H : SigSpan h₀ h₁ D D')
    (H' : SigSpan h₁ h₂ D' D'') : SigSpan h₀ h₂ D D'' := by
  refine ⟨fun k => ceTrans (H.1 k) (H'.1 k), fun {r} k i i'' ri => ?_, fun {r} k i a i'' a'' ri ra => ?_,
    fun {r} k i a b i'' a'' b'' ri ra rb => ?_⟩
  · have ri₁ : Related (C.S r) i ((C.S r).cast (H.1 k) i) := Related.cast _ _
    exact ceTrans (H.2.1 k i _ ri₁) (H'.2.1 k _ i'' (Related.trans (Related.symm ri₁) ri))
  · have ri₁ : Related (C.S r) i ((C.S r).cast (H.1 k) i) := Related.cast _ _
    have ra₁ : Related (C.S r) a ((C.S r).cast (H.2.1 k i _ ri₁) a) := Related.cast _ _
    exact ceTrans (H.2.2.1 k i a _ _ ri₁ ra₁)
      (H'.2.2.1 k _ _ i'' a'' (Related.trans (Related.symm ri₁) ri) (Related.trans (Related.symm ra₁) ra))
  · have ri₁ : Related (C.S r) i ((C.S r).cast (H.1 k) i) := Related.cast _ _
    have ra₁ : Related (C.S r) a ((C.S r).cast (H.2.1 k i _ ri₁) a) := Related.cast _ _
    have rb₁ : Related (C.S r) b ((C.S r).cast (H.2.2.1 k i a _ _ ri₁ ra₁) b) := Related.cast _ _
    exact Related.trans (H.2.2.2 k i a b _ _ _ ri₁ ra₁ rb₁)
      (H'.2.2.2 k _ _ _ i'' a'' b'' (Related.trans (Related.symm ri₁) ri)
        (Related.trans (Related.symm ra₁) ra) (Related.trans (Related.symm rb₁) rb))

/-- Signatures that agree below a stage agree below every later stage. -/
theorem mono {h₀ : K.le t p} {h₁ : K.le t p'} (H : SigSpan h₀ h₁ D D') {s : K.P} (k : K.le s t) :
    SigSpan (K.trans k h₀) (K.trans k h₁) D D' :=
  ⟨fun k' => H.1 (K.trans k' k), fun k' i i' r => H.2.1 (K.trans k' k) i i' r,
    fun k' i a i' a' ri ra => H.2.2.1 (K.trans k' k) i a i' a' ri ra,
    fun k' i a b i' a' b' ri ra rb => H.2.2.2 (K.trans k' k) i a b i' a' b' ri ra rb⟩

/-- The relation of `SheafModel.FullModel` between a signature and a signature at a later stage. -/
theorem ofAlong {q : K.P} {h : K.le q p} {D₁ : WSig C q ℓI ℓA ℓB} (H : WSig.Along h D D₁) :
    SigSpan h (K.refl q) D D₁ :=
  ⟨fun k => ceTrans (ceSymm (C.resU_trans h k D.I)) (C.resU_congr k H.1),
    fun k i i' r => H.2.1 k i i' r, fun k i a i' a' ri ra => H.2.2.1 k i a i' a' ri ra,
    fun k i a b i' a' b' ri ra rb => H.2.2.2 k i a b i' a' b' ri ra rb⟩

section Along

variable {s : K.P} {h : K.le s p} {h' : K.le t p'} (k : K.le t s) (H : SigSpan (K.trans k h) h' D D')
include H

theorem I_along : CodeAlong C k (C.resU h D.I) (C.resU h' D'.I) :=
  ceTrans (C.resU_trans h k D.I) (H.1 (K.refl t))

theorem A_along {x : (C.S s).El (C.resU h D.I)} {y : (C.S t).El (C.resU h' D'.I)} (r : ElAlong C k x y) :
    CodeAlong C k (D.A.fam h x) (D'.A.fam h' y) :=
  ceTrans (D.A.nat h k x) (H.2.1 (K.refl t) _ y (Related.trans (Related.symm (Related.cast _ _)) r))

theorem B_along {x : (C.S s).El (C.resU h D.I)} {y : (C.S t).El (C.resU h' D'.I)}
    {a : (C.S s).El (D.A.fam h x)} {a' : (C.S t).El (D'.A.fam h' y)} (r : ElAlong C k x y)
    (ra : ElAlong C k a a') : CodeAlong C k (D.B h x a) (D'.B h' y a') :=
  ceTrans (D.B_coh h k x a (resR C h k x) (D.resA h k x a) (Related.cast _ _) (Related.cast _ _))
    (H.2.2.1 (K.refl t) _ _ y a' (Related.trans (Related.symm (Related.cast _ _)) r)
      (Related.trans (Related.symm (Related.cast _ _)) ra))

theorem src_along {x : (C.S s).El (C.resU h D.I)} {y : (C.S t).El (C.resU h' D'.I)}
    {a : (C.S s).El (D.A.fam h x)} {a' : (C.S t).El (D'.A.fam h' y)} {b : (C.S s).El (D.B h x a)}
    {b' : (C.S t).El (D'.B h' y a')} (r : ElAlong C k x y) (ra : ElAlong C k a a') (rb : ElAlong C k b b') :
    ElAlong C k (D.src h x a b) (D'.src h' y a' b') :=
  Related.trans
    (D.src_coh h k x a b (resR C h k x) (D.resA h k x a)
      ((C.S t).cast (D.B_coh h k x a (resR C h k x) (D.resA h k x a) (Related.cast _ _) (Related.cast _ _))
        (C.resEl k b))
      (Related.cast _ _) (Related.cast _ _) (Related.cast _ _))
    (H.2.2.2 (K.refl t) _ _ _ y a' b' (Related.trans (Related.symm (Related.cast _ _)) r)
      (Related.trans (Related.symm (Related.cast _ _)) ra) (Related.trans (Related.symm (Related.cast _ _)) rb))

end Along

end SigSpan

/-! ## The context of the signatures -/

/-- A signature at a stage `p` seen from a stage `s ≤ p`. -/
structure SigPt (C : KripkeCore.{v, v} K) (ℓI ℓA ℓB : Nat) (s : K.P) : Type v where
  /-- The stage of the signature. -/
  p : K.P
  /-- The arrow from the stage of the point. -/
  h : K.le s p
  /-- The signature. -/
  D : WSig C p ℓI ℓA ℓB

variable (C) in
/-- **The context of the signatures of indexed W-types**: the signatures at the stages above, related when they
agree below the later stage. -/
def sigCtx (ℓI ℓA ℓB : Nat) : Ctx K where
  V := SigPt C ℓI ℓA ℓB
  R := fun k X Y => SigSpan (K.trans k X.h) Y.h X.D Y.D
  R_refl := fun _ X => SigSpan.refl _ _ X.D
  R_symm := fun H => SigSpan.symm H
  R_trans := fun {_ _ _ _ h' _ _ _} H H' => SigSpan.trans (SigSpan.mono H h') H'
  res := fun k X => ⟨X.p, K.trans k X.h, X.D⟩
  res_R := fun _ X => SigSpan.refl _ _ X.D
  R_func := fun H H' => SigSpan.trans (SigSpan.symm H) H'

end Generic

/-! ## The data of a signature as terms of the universe -/

namespace PresheafModel

section Terms

variable (K : BasePreorder.{u + 1}) (ℓI ℓA ℓB : Nat)

/-- The context of the signatures of the presheaf model. -/
noncomputable abbrev SigCtx : Ctx K := sigCtx (presheafCore K) ℓI ℓA ℓB

/-- The code of the indices. -/
noncomputable def sigI : Tm (SigCtx K ℓI ℓA ℓB) (Ty.U (SigCtx K ℓI ℓA ℓB)) where
  V := fun _ X => up ((presheafCore K).resU X.h X.D.I)
  R := fun {_ _ k _ _} H => (codeAlong_iff k _ _).mp (SigSpan.I_along k H)

/-- The context of the signatures with an index. -/
noncomputable abbrev SigICtx : Ctx K := ext (SigCtx K ℓI ℓA ℓB) (ElCode (sigI K ℓI ℓA ℓB))

/-- The code of the shapes at an index. -/
noncomputable def sigA : Tm (SigICtx K ℓI ℓA ℓB) (Ty.U (SigICtx K ℓI ℓA ℓB)) where
  V := fun _ X => up (X.1.D.A.fam X.1.h X.2)
  R := fun {_ _ k X Y} e => (codeAlong_iff k _ _).mp
    (SigSpan.A_along k e.fst
      ((elAlong_iff k (A := (presheafCore K).resU X.1.h X.1.D.I) (A₁ := (presheafCore K).resU Y.1.h Y.1.D.I)
        X.2 Y.2).mpr ⟨(sigI K ℓI ℓA ℓB).R e.fst, e.snd⟩))

/-- The context of the signatures with an index and a shape. -/
noncomputable abbrev SigACtx : Ctx K := ext (SigICtx K ℓI ℓA ℓB) (ElCode (sigA K ℓI ℓA ℓB))

/-- The code of the positions of a shape. -/
noncomputable def sigB : Tm (SigACtx K ℓI ℓA ℓB) (Ty.U (SigACtx K ℓI ℓA ℓB)) where
  V := fun _ X => up (X.1.1.D.B X.1.1.h X.1.2 X.2)
  R := fun {_ _ k X Y} e => (codeAlong_iff k _ _).mp
    (SigSpan.B_along k e.fst.fst
      ((elAlong_iff k (A := (presheafCore K).resU X.1.1.h X.1.1.D.I)
        (A₁ := (presheafCore K).resU Y.1.1.h Y.1.1.D.I) X.1.2 Y.1.2).mpr
        ⟨(sigI K ℓI ℓA ℓB).R e.fst.fst, e.fst.snd⟩)
      ((elAlong_iff k (A := X.1.1.D.A.fam X.1.1.h X.1.2) (A₁ := Y.1.1.D.A.fam Y.1.1.h Y.1.2) X.2 Y.2).mpr
        ⟨(sigA K ℓI ℓA ℓB).R e.fst, e.snd⟩))

/-- The context of the signatures with an index, a shape and a position. -/
noncomputable abbrev SigBCtx : Ctx K := ext (SigACtx K ℓI ℓA ℓB) (ElCode (sigB K ℓI ℓA ℓB))

/-- The index of the subtree at a position. -/
noncomputable def sigSrc : Tm (SigBCtx K ℓI ℓA ℓB)
    ((ElCode (sigI K ℓI ℓA ℓB)).sub ((wk (ElCode (sigI K ℓI ℓA ℓB))).comp
      ((wk (ElCode (sigA K ℓI ℓA ℓB))).comp (wk (ElCode (sigB K ℓI ℓA ℓB)))))) where
  V := fun _ X => X.1.1.1.D.src X.1.1.1.h X.1.1.2 X.1.2 X.2
  R := fun {_ _ k X Y} e =>
    ((elAlong_iff k (A := (presheafCore K).resU X.1.1.1.h X.1.1.1.D.I)
        (A₁ := (presheafCore K).resU Y.1.1.1.h Y.1.1.1.D.I) _ _).mp
      (SigSpan.src_along k e.fst.fst.fst
        ((elAlong_iff k (A := (presheafCore K).resU X.1.1.1.h X.1.1.1.D.I)
          (A₁ := (presheafCore K).resU Y.1.1.1.h Y.1.1.1.D.I) X.1.1.2 Y.1.1.2).mpr
          ⟨(sigI K ℓI ℓA ℓB).R e.fst.fst.fst, e.fst.fst.snd⟩)
        ((elAlong_iff k (A := X.1.1.1.D.A.fam X.1.1.1.h X.1.1.2) (A₁ := Y.1.1.1.D.A.fam Y.1.1.1.h Y.1.1.2)
          X.1.2 Y.1.2).mpr ⟨(sigA K ℓI ℓA ℓB).R e.fst.fst, e.fst.snd⟩)
        ((elAlong_iff k (A := X.1.1.1.D.B X.1.1.1.h X.1.1.2 X.1.2) (A₁ := Y.1.1.1.D.B Y.1.1.1.h Y.1.1.2 Y.1.2)
          X.2 Y.2).mpr ⟨(sigB K ℓI ℓA ℓB).R e.fst, e.snd⟩))).2

variable {K ℓI ℓA ℓB}

/-- A signature with an index at a later stage, as an element of the context. -/
abbrev sigPt {p q : K.P} (h : K.le q p) (D : WSig (presheafCore K) p ℓI ℓA ℓB)
    (x : (stage K q).El ((presheafCore K).resU h D.I)) : (SigICtx K ℓI ℓA ℓB).V q :=
  ⟨⟨p, h, D⟩, x⟩

/-- The edge of the context of the signatures with an index, from signatures that agree and related indices. -/
theorem sigEdge {s t : K.P} (k : K.le t s) {X : SigPt (presheafCore K) ℓI ℓA ℓB s}
    {Y : SigPt (presheafCore K) ℓI ℓA ℓB t} (H : SigSpan (K.trans k X.h) Y.h X.D Y.D)
    {x : (stage K s).El ((presheafCore K).resU X.h X.D.I)} {y : (stage K t).El ((presheafCore K).resU Y.h Y.D.I)}
    (r : ElAlong (presheafCore K) k x y) : (SigICtx K ℓI ℓA ℓB).R k ⟨X, x⟩ ⟨Y, y⟩ :=
  ⟨H, ((elAlong_iff k (A := (presheafCore K).resU X.h X.D.I) (A₁ := (presheafCore K).resU Y.h Y.D.I) x y).mp
    r).2⟩

/-- The relation of the indices along an edge of the context. -/
theorem sigEdge_el {s t : K.P} {k : K.le t s} {X : (SigICtx K ℓI ℓA ℓB).V s} {Y : (SigICtx K ℓI ℓA ℓB).V t}
    (e : (SigICtx K ℓI ℓA ℓB).R k X Y) :
    ElAlong (presheafCore K) k (A := (presheafCore K).resU X.1.h X.1.D.I)
      (A₁ := (presheafCore K).resU Y.1.h Y.1.D.I) X.2 Y.2 :=
  (elAlong_iff k (A := (presheafCore K).resU X.1.h X.1.D.I) (A₁ := (presheafCore K).resU Y.1.h Y.1.D.I)
    X.2 Y.2).mpr ⟨(sigI K ℓI ℓA ℓB).R e.fst, e.snd⟩

end Terms

/-! ## The code of the W-type -/

section Code

variable {K₀ : BasePreorder.{u}} {ℓI ℓA ℓB : Nat}

/-- The term of the universe of the code of the W-type over the signatures with an index. -/
noncomputable abbrev wTm (K₀ : BasePreorder.{u}) (ℓI ℓA ℓB : Nat) :
    Tm (SigICtx (BasePreorder.lift K₀) ℓI ℓA ℓB) (Ty.U (SigICtx (BasePreorder.lift K₀) ℓI ℓA ℓB)) :=
  Tm.codeW (sigI (BasePreorder.lift K₀) ℓI ℓA ℓB) (sigA (BasePreorder.lift K₀) ℓI ℓA ℓB)
    (sigB (BasePreorder.lift K₀) ℓI ℓA ℓB) (sigSrc (BasePreorder.lift K₀) ℓI ℓA ℓB)

/-- **The code of the indexed W-type** of a signature at an index, of a positive level. -/
noncomputable def wCode : {ℓW : Nat} → 1 ≤ ℓW → {s : (BasePreorder.lift K₀).P} →
    (SigICtx (BasePreorder.lift K₀) ℓI ℓA ℓB).V s → PU (BasePreorder.lift K₀) s ℓW
  | 0, lv, _, _ => absurd lv (Nat.not_succ_le_zero 0)
  | _ + 1, _, s, δ => (wTm K₀ ℓI ℓA ℓB).V s δ

/-- The presheaf of codes of the code of the W-type. -/
theorem up_wCode : ∀ {ℓW : Nat} (lv : 1 ≤ ℓW) {s : (BasePreorder.lift K₀).P}
    (δ : (SigICtx (BasePreorder.lift K₀) ℓI ℓA ℓB).V s), up (wCode lv δ) = (wTm K₀ ℓI ℓA ℓB).V s δ
  | 0, lv, _, _ => absurd lv (Nat.not_succ_le_zero 0)
  | _ + 1, _, _, _ => rfl

/-- The code of the W-type is natural along the edges of the context. -/
theorem wCode_along {ℓW : Nat} (lv : 1 ≤ ℓW) {s t : (BasePreorder.lift K₀).P}
    {k : (BasePreorder.lift K₀).le t s} {δ : (SigICtx (BasePreorder.lift K₀) ℓI ℓA ℓB).V s}
    {δ' : (SigICtx (BasePreorder.lift K₀) ℓI ℓA ℓB).V t}
    (e : (SigICtx (BasePreorder.lift K₀) ℓI ℓA ℓB).R k δ δ') :
    CodeAlong (presheafCore (BasePreorder.lift K₀)) k (wCode lv δ) (wCode lv δ') := by
  cases ℓW with
  | zero => exact absurd lv (Nat.not_succ_le_zero 0)
  | succ n => exact (wTm K₀ ℓI ℓA ℓB).R e

/-- **The Kripke family of the trees** of a signature over its indices. -/
noncomputable def wFam {ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) {p : (BasePreorder.lift K₀).P}
    (D : WSig (presheafCore (BasePreorder.lift K₀)) p ℓI ℓA ℓB) :
    KripkeFamily (presheafCore (BasePreorder.lift K₀)) D.I ℓW where
  fam := fun h x => wCode lv.2.2.2 (sigPt h D x)
  resp := fun {q} h {_ _} r => CodeAlong.codeEq
    (wCode_along lv.2.2.2 (sigEdge ((BasePreorder.lift K₀).refl q) (X := ⟨p, h, D⟩) (Y := ⟨p, h, D⟩)
      (SigSpan.refl _ _ D) (ElAlong.of_related (Related.of_eqv r))))
  nat := fun {_ _} h h' _ =>
    wCode_along lv.2.2.2 (sigEdge h' (X := ⟨p, h, D⟩) (Y := ⟨p, (BasePreorder.lift K₀).trans h' h, D⟩)
      (SigSpan.refl _ _ D) (Related.cast _ _))

/-- The family of the trees respects signatures that agree below a stage. -/
theorem wFam_span {ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) {p p' t : (BasePreorder.lift K₀).P}
    {D : WSig (presheafCore (BasePreorder.lift K₀)) p ℓI ℓA ℓB}
    {D' : WSig (presheafCore (BasePreorder.lift K₀)) p' ℓI ℓA ℓB} {h₀ : (BasePreorder.lift K₀).le t p}
    {h₁ : (BasePreorder.lift K₀).le t p'} (H : SigSpan h₀ h₁ D D')
    {y : (stage (BasePreorder.lift K₀) t).El ((presheafCore (BasePreorder.lift K₀)).resU h₀ D.I)}
    {y₁ : (stage (BasePreorder.lift K₀) t).El ((presheafCore (BasePreorder.lift K₀)).resU h₁ D'.I)}
    (r : Related (stage (BasePreorder.lift K₀) t) y y₁) :
    (stage (BasePreorder.lift K₀) t).CodeEq ((wFam lv D).fam h₀ y) ((wFam lv D').fam h₁ y₁) :=
  CodeAlong.codeEq (C := presheafCore (BasePreorder.lift K₀))
    (wCode_along lv.2.2.2 (sigEdge ((BasePreorder.lift K₀).refl t) (X := ⟨p, h₀, D⟩) (Y := ⟨p', h₁, D'⟩) H
      (ElAlong.of_related r)))

/-- The family of the trees respects related signatures. -/
theorem wFam_along {p q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p) {ℓW : Nat}
    (lv : WLevel ℓI ℓA ℓB ℓW) {D : WSig (presheafCore (BasePreorder.lift K₀)) p ℓI ℓA ℓB}
    {D₁ : WSig (presheafCore (BasePreorder.lift K₀)) q ℓI ℓA ℓB} (H : WSig.Along h D D₁) :
    FamilyAlong (presheafCore (BasePreorder.lift K₀)) h (wFam lv D) (wFam lv D₁) :=
  fun h' _ _ r => wFam_span lv ((SigSpan.ofAlong H).mono h') r

end Code

end PresheafModel

end SheafModel
