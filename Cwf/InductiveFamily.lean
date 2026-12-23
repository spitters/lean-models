/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Quot

/-!
# Inductive families

`InductiveF M P` is the structure of indexed W-types over a natural model `M` with `Π`-types `P`. An inductive family over
`Γ` is given by

* the type of indices `I`;
* the shapes `A` of the nodes at an index;
* the positions `B` of a shape;
* the index `src` of the child at a position (`childIndexHom` is the corresponding morphism into `ext Γ I`).

`W I A B src` is the family, a type over `ext Γ I`; its level does not depend on the level of `I`. It has a generic constructor
`supHom` from the context `argCtx` of a shape and its children, a recursor `fold` into every family over `ext Γ I` with its
computation rule `fold_sup`, and induction into propositions (`ind`). The type former, the constructor and the recursor are
natural in the context (`subTy_W`, `supHom_wk`, `subTm_fold`).

Lean's inductive families and mutual inductive types are of this form. In extensional type theory indexed W-types are the
initial algebras of the dependent polynomial functors of N. Gambino and M. Hyland, *Wellfounded trees and dependent polynomial
functors*, 2004.
-/

namespace Cwf

universe u v w

namespace CwF

variable {C : Cat.{u, v}} (M : CwF.{u, v, w} C) (P : M.PiF Level.imax)

/-- The projection from the positions to `Γ`. -/
abbrev positionProj {ℓI ℓA ℓB : Nat} {Γ : C.Obj} (I : M.Ty ℓI Γ) (A : M.Ty ℓA (M.ext Γ I))
    (B : M.Ty ℓB (M.ext (M.ext Γ I) A)) : C.Hom (M.ext (M.ext (M.ext Γ I) A) B) Γ :=
  C.comp (M.p B) (C.comp (M.p A) (M.p I))

/-- The index of the child at a position, as a morphism into `ext Γ I`. -/
abbrev childIndexHom {ℓI ℓA ℓB : Nat} {Γ : C.Obj} (I : M.Ty ℓI Γ) (A : M.Ty ℓA (M.ext Γ I))
    (B : M.Ty ℓB (M.ext (M.ext Γ I) A)) (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B))
    (h : M.tp src = M.subTy (M.positionProj I A B) I) :
    C.Hom (M.ext (M.ext (M.ext Γ I) A) B) (M.ext Γ I) :=
  M.pair (M.positionProj I A B) src h

/-- The type of the children at a shape: `Π (b : B), X (src b)`. -/
def childrenTy {ℓI ℓA ℓB k : Nat} {Γ : C.Obj} (I : M.Ty ℓI Γ) (A : M.Ty ℓA (M.ext Γ I))
    (B : M.Ty ℓB (M.ext (M.ext Γ I) A)) (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B))
    (h : M.tp src = M.subTy (M.positionProj I A B) I) (X : M.Ty k (M.ext Γ I)) :
    M.Ty (Level.imax ℓB k) (M.ext (M.ext Γ I) A) :=
  P.Pi B (M.subTy (M.childIndexHom I A B src h) X)

/-- The argument context of a constructor: a shape at an index and its children. -/
abbrev argCtx {ℓI ℓA ℓB k : Nat} {Γ : C.Obj} (I : M.Ty ℓI Γ) (A : M.Ty ℓA (M.ext Γ I))
    (B : M.Ty ℓB (M.ext (M.ext Γ I) A)) (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B))
    (h : M.tp src = M.subTy (M.positionProj I A B) I) (X : M.Ty k (M.ext Γ I)) : C.Obj :=
  M.ext (M.ext (M.ext Γ I) A) (M.childrenTy P I A B src h X)

/-- The positions in the argument context. -/
abbrev positionTy {ℓI ℓA ℓB k : Nat} {Γ : C.Obj} (I : M.Ty ℓI Γ) (A : M.Ty ℓA (M.ext Γ I))
    (B : M.Ty ℓB (M.ext (M.ext Γ I) A)) (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B))
    (h : M.tp src = M.subTy (M.positionProj I A B) I) (X : M.Ty k (M.ext Γ I)) :
    M.Ty ℓB (M.argCtx P I A B src h X) :=
  M.subTy (M.p (M.childrenTy P I A B src h X)) B

theorem tp_q_childrenTy {ℓI ℓA ℓB k : Nat} {Γ : C.Obj} (I : M.Ty ℓI Γ) (A : M.Ty ℓA (M.ext Γ I))
    (B : M.Ty ℓB (M.ext (M.ext Γ I) A)) (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B))
    (h : M.tp src = M.subTy (M.positionProj I A B) I) (X : M.Ty k (M.ext Γ I)) :
    M.tp (M.q (M.childrenTy P I A B src h X)) =
      P.Pi (M.positionTy P I A B src h X)
        (M.subTy (M.wk (M.p (M.childrenTy P I A B src h X)) B) (M.subTy (M.childIndexHom I A B src h) X)) := by
  rw [M.tp_q]
  exact P.subTy_Pi (M.p (M.childrenTy P I A B src h X)) B (M.subTy (M.childIndexHom I A B src h) X)

/-- The children of the generic node, as a term over the positions. -/
def child {ℓI ℓA ℓB k : Nat} {Γ : C.Obj} (I : M.Ty ℓI Γ) (A : M.Ty ℓA (M.ext Γ I))
    (B : M.Ty ℓB (M.ext (M.ext Γ I) A)) (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B))
    (h : M.tp src = M.subTy (M.positionProj I A B) I) (X : M.Ty k (M.ext Γ I)) :
    M.Tm k (M.ext (M.argCtx P I A B src h X) (M.positionTy P I A B src h X)) :=
  P.unlam _ _ (M.q (M.childrenTy P I A B src h X)) (M.tp_q_childrenTy P I A B src h X)

theorem tp_child {ℓI ℓA ℓB k : Nat} {Γ : C.Obj} (I : M.Ty ℓI Γ) (A : M.Ty ℓA (M.ext Γ I))
    (B : M.Ty ℓB (M.ext (M.ext Γ I) A)) (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B))
    (h : M.tp src = M.subTy (M.positionProj I A B) I) (X : M.Ty k (M.ext Γ I)) :
    M.tp (M.child P I A B src h X) =
      M.subTy (C.comp (M.wk (M.p (M.childrenTy P I A B src h X)) B) (M.childIndexHom I A B src h)) X := by
  rw [child, P.tp_unlam, ← M.subTy_comp]

/-- **The `b`-th child of the generic node** with its index, as a morphism into
`ext (ext Γ I) X`. -/
def childHom {ℓI ℓA ℓB k : Nat} {Γ : C.Obj} (I : M.Ty ℓI Γ) (A : M.Ty ℓA (M.ext Γ I))
    (B : M.Ty ℓB (M.ext (M.ext Γ I) A)) (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B))
    (h : M.tp src = M.subTy (M.positionProj I A B) I) (X : M.Ty k (M.ext Γ I)) :
    C.Hom (M.ext (M.argCtx P I A B src h X) (M.positionTy P I A B src h X)) (M.ext (M.ext Γ I) X) :=
  M.pair (C.comp (M.wk (M.p (M.childrenTy P I A B src h X)) B) (M.childIndexHom I A B src h))
    (M.child P I A B src h X) (M.tp_child P I A B src h X)

variable {M} in
/-- `wk` followed by a projection and a morphism. -/
theorem wk_p_assoc {ℓ₀ : Nat} {Θ Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A₀ : M.Ty ℓ₀ Γ)
    (h : C.Hom Γ Θ) :
    C.comp (M.wk σ A₀) (C.comp (M.p A₀) h) = C.comp (M.p (M.subTy σ A₀)) (C.comp σ h) := by
  rw [← C.assoc, M.wk_p, C.assoc]

section

variable {ℓI ℓA ℓB : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (I : M.Ty ℓI Γ)
  (A : M.Ty ℓA (M.ext Γ I)) (B : M.Ty ℓB (M.ext (M.ext Γ I) A))
  (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B)) (h : M.tp src = M.subTy (M.positionProj I A B) I)
  (h' : M.tp (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) =
    M.subTy (M.positionProj (M.subTy σ I) (M.subTy (M.wk σ I) A) (M.subTy (M.wk (M.wk σ I) A) B))
      (M.subTy σ I))

/-- **The index of the child at a position is natural.** -/
theorem childIndexHom_natural :
    C.comp (M.wk (M.wk (M.wk σ I) A) B) (M.childIndexHom I A B src h) =
      C.comp (M.childIndexHom (M.subTy σ I) (M.subTy (M.wk σ I) A) (M.subTy (M.wk (M.wk σ I) A) B)
        (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) h') (M.wk σ I) := by
  apply M.hom_ext
  · rw [C.assoc, childIndexHom, M.p_pair, positionProj, wk_p_assoc, wk_p_assoc, M.wk_p,
      C.assoc (M.childIndexHom _ _ _ _ _), M.wk_p, ← C.assoc (M.childIndexHom _ _ _ _ _), childIndexHom, M.p_pair,
      positionProj]
    simp only [C.assoc]
  · rw [M.subTm_comp, childIndexHom, M.q_pair, M.subTm_comp, M.wk_q, childIndexHom, M.q_pair]

/-- **The type of the children is natural.** -/
theorem subTy_childrenTy {k : Nat} (X : M.Ty k (M.ext Γ I)) :
    M.subTy (M.wk (M.wk σ I) A) (M.childrenTy P I A B src h X) =
      M.childrenTy P (M.subTy σ I) (M.subTy (M.wk σ I) A) (M.subTy (M.wk (M.wk σ I) A) B)
        (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) h' (M.subTy (M.wk σ I) X) := by
  rw [childrenTy, childrenTy, P.subTy_Pi, ← M.subTy_comp (M.wk _ _) (M.childIndexHom _ _ _ _ _),
    M.childIndexHom_natural σ I A B src h h', M.subTy_comp]

/-- The weakening of the argument context of an indexed family along `σ`. -/
def wkArg {k : Nat} (X : M.Ty k (M.ext Γ I)) :
    C.Hom (M.argCtx P (M.subTy σ I) (M.subTy (M.wk σ I) A) (M.subTy (M.wk (M.wk σ I) A) B)
      (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) h' (M.subTy (M.wk σ I) X))
      (M.argCtx P I A B src h X) :=
  C.comp (M.reext (M.subTy_childrenTy P σ I A B src h h' X).symm)
    (M.wk (M.wk (M.wk σ I) A) (M.childrenTy P I A B src h X))

end

/-- **Indexed W-types** (inductive families): the generic constructor, the recursor into
families with `ι`, induction into propositions, and the naturality of the type former, of the
constructor and of the recursor. -/
structure InductiveF where
  /-- The inductive family. -/
  W : {ℓI ℓA ℓB : Nat} → {Γ : C.Obj} → (I : M.Ty ℓI Γ) → (A : M.Ty ℓA (M.ext Γ I)) →
    (B : M.Ty ℓB (M.ext (M.ext Γ I) A)) → (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B)) →
    M.tp src = M.subTy (M.positionProj I A B) I → M.Ty (max 1 (max ℓA ℓB)) (M.ext Γ I)
  /-- The generic constructor, a morphism over `ext Γ I`. -/
  supHom : {ℓI ℓA ℓB : Nat} → {Γ : C.Obj} → (I : M.Ty ℓI Γ) → (A : M.Ty ℓA (M.ext Γ I)) →
    (B : M.Ty ℓB (M.ext (M.ext Γ I) A)) → (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B)) →
    (h : M.tp src = M.subTy (M.positionProj I A B) I) →
    C.Hom (M.argCtx P I A B src h (W I A B src h)) (M.ext (M.ext Γ I) (W I A B src h))
  supHom_p : ∀ {ℓI ℓA ℓB : Nat} {Γ : C.Obj} (I : M.Ty ℓI Γ) (A : M.Ty ℓA (M.ext Γ I))
    (B : M.Ty ℓB (M.ext (M.ext Γ I) A)) (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B))
    (h : M.tp src = M.subTy (M.positionProj I A B) I),
    C.comp (supHom I A B src h) (M.p (W I A B src h)) =
      C.comp (M.p (M.childrenTy P I A B src h (W I A B src h))) (M.p A)
  /-- The recursor into a family over `ext Γ I`. -/
  fold : {ℓI ℓA ℓB k : Nat} → {Γ : C.Obj} → (I : M.Ty ℓI Γ) → (A : M.Ty ℓA (M.ext Γ I)) →
    (B : M.Ty ℓB (M.ext (M.ext Γ I) A)) → (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B)) →
    (h : M.tp src = M.subTy (M.positionProj I A B) I) → (X : M.Ty k (M.ext Γ I)) →
    (alg : M.Tm k (M.argCtx P I A B src h X)) →
    M.tp alg = M.subTy (C.comp (M.p (M.childrenTy P I A B src h X)) (M.p A)) X →
    M.Tm k (M.ext (M.ext Γ I) (W I A B src h))
  tp_fold : ∀ {ℓI ℓA ℓB k : Nat} {Γ : C.Obj} (I : M.Ty ℓI Γ) (A : M.Ty ℓA (M.ext Γ I))
    (B : M.Ty ℓB (M.ext (M.ext Γ I) A)) (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B))
    (h : M.tp src = M.subTy (M.positionProj I A B) I) (X : M.Ty k (M.ext Γ I))
    (alg : M.Tm k (M.argCtx P I A B src h X))
    (ha : M.tp alg = M.subTy (C.comp (M.p (M.childrenTy P I A B src h X)) (M.p A)) X),
    M.tp (fold I A B src h X alg ha) = M.subTy (M.p (W I A B src h)) X
  /-- `ι`: the recursor after the constructor is the algebra at the folded children. -/
  fold_sup : ∀ {ℓI ℓA ℓB k : Nat} {Γ : C.Obj} (I : M.Ty ℓI Γ) (A : M.Ty ℓA (M.ext Γ I))
    (B : M.Ty ℓB (M.ext (M.ext Γ I) A)) (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B))
    (h : M.tp src = M.subTy (M.positionProj I A B) I) (X : M.Ty k (M.ext Γ I))
    (alg : M.Tm k (M.argCtx P I A B src h X))
    (ha : M.tp alg = M.subTy (C.comp (M.p (M.childrenTy P I A B src h X)) (M.p A)) X)
    (hl : M.tp (P.lam (M.positionTy P I A B src h (W I A B src h))
        (M.subTm (M.childHom P I A B src h (W I A B src h)) (fold I A B src h X alg ha))) =
      M.subTy (M.p (M.childrenTy P I A B src h (W I A B src h))) (M.childrenTy P I A B src h X)),
    M.subTm (supHom I A B src h) (fold I A B src h X alg ha) =
      M.subTm (M.pair (M.p (M.childrenTy P I A B src h (W I A B src h)))
        (P.lam (M.positionTy P I A B src h (W I A B src h))
          (M.subTm (M.childHom P I A B src h (W I A B src h)) (fold I A B src h X alg ha))) hl)
        alg
  /-- Induction into propositions. -/
  ind : {ℓI ℓA ℓB : Nat} → {Γ : C.Obj} → (I : M.Ty ℓI Γ) → (A : M.Ty ℓA (M.ext Γ I)) →
    (B : M.Ty ℓB (M.ext (M.ext Γ I) A)) → (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B)) →
    (h : M.tp src = M.subTy (M.positionProj I A B) I) →
    (Q : M.Ty 0 (M.ext (M.ext Γ I) (W I A B src h))) →
    (m : M.Tm 0 (M.ext (M.argCtx P I A B src h (W I A B src h))
      (P.piProp (M.positionTy P I A B src h (W I A B src h))
        (M.subTy (M.childHom P I A B src h (W I A B src h)) Q)))) →
    M.tp m = M.subTy (C.comp (M.p _) (supHom I A B src h)) Q →
    M.Tm 0 (M.ext (M.ext Γ I) (W I A B src h))
  tp_ind : ∀ {ℓI ℓA ℓB : Nat} {Γ : C.Obj} (I : M.Ty ℓI Γ) (A : M.Ty ℓA (M.ext Γ I))
    (B : M.Ty ℓB (M.ext (M.ext Γ I) A)) (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B))
    (h : M.tp src = M.subTy (M.positionProj I A B) I)
    (Q : M.Ty 0 (M.ext (M.ext Γ I) (W I A B src h)))
    (m : M.Tm 0 (M.ext (M.argCtx P I A B src h (W I A B src h))
      (P.piProp (M.positionTy P I A B src h (W I A B src h))
        (M.subTy (M.childHom P I A B src h (W I A B src h)) Q))))
    (hm : M.tp m = M.subTy (C.comp (M.p _) (supHom I A B src h)) Q),
    M.tp (ind I A B src h Q m hm) = Q
  /-- The type former is natural. -/
  subTy_W : ∀ {ℓI ℓA ℓB : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (I : M.Ty ℓI Γ)
    (A : M.Ty ℓA (M.ext Γ I)) (B : M.Ty ℓB (M.ext (M.ext Γ I) A))
    (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B)) (h : M.tp src = M.subTy (M.positionProj I A B) I)
    (h' : M.tp (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) =
      M.subTy (M.positionProj (M.subTy σ I) (M.subTy (M.wk σ I) A) (M.subTy (M.wk (M.wk σ I) A) B))
        (M.subTy σ I)),
    M.subTy (M.wk σ I) (W I A B src h) =
      W (M.subTy σ I) (M.subTy (M.wk σ I) A) (M.subTy (M.wk (M.wk σ I) A) B)
        (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) h'

  /-- The constructor is natural (as `WF.supHom_wk`): along `σ`, the constructor of the
  substituted family is the weakened constructor. -/
  supHom_wk : ∀ {ℓI ℓA ℓB : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (I : M.Ty ℓI Γ)
    (A : M.Ty ℓA (M.ext Γ I)) (B : M.Ty ℓB (M.ext (M.ext Γ I) A))
    (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B)) (h : M.tp src = M.subTy (M.positionProj I A B) I)
    (h' : M.tp (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) =
      M.subTy (M.positionProj (M.subTy σ I) (M.subTy (M.wk σ I) A) (M.subTy (M.wk (M.wk σ I) A) B))
        (M.subTy σ I)),
    C.comp (supHom (M.subTy σ I) (M.subTy (M.wk σ I) A) (M.subTy (M.wk (M.wk σ I) A) B)
        (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) h')
      (C.comp (M.reext (subTy_W σ I A B src h h').symm) (M.wk (M.wk σ I) (W I A B src h))) =
    C.comp (M.reext (congrArg (M.childrenTy P (M.subTy σ I) (M.subTy (M.wk σ I) A)
        (M.subTy (M.wk (M.wk σ I) A) B) (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) h')
        (subTy_W σ I A B src h h')).symm)
      (C.comp (M.wkArg P σ I A B src h h' (W I A B src h)) (supHom I A B src h))
  /-- The recursor is natural (as `WF.subTm_fold`). -/
  subTm_fold : ∀ {ℓI ℓA ℓB k : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (I : M.Ty ℓI Γ)
    (A : M.Ty ℓA (M.ext Γ I)) (B : M.Ty ℓB (M.ext (M.ext Γ I) A))
    (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B)) (h : M.tp src = M.subTy (M.positionProj I A B) I)
    (h' : M.tp (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) =
      M.subTy (M.positionProj (M.subTy σ I) (M.subTy (M.wk σ I) A) (M.subTy (M.wk (M.wk σ I) A) B))
        (M.subTy σ I))
    (X : M.Ty k (M.ext Γ I)) (alg : M.Tm k (M.argCtx P I A B src h X))
    (ha : M.tp alg = M.subTy (C.comp (M.p (M.childrenTy P I A B src h X)) (M.p A)) X)
    (ha' : M.tp (M.subTm (M.wkArg P σ I A B src h h' X) alg) =
      M.subTy (C.comp (M.p (M.childrenTy P (M.subTy σ I) (M.subTy (M.wk σ I) A)
        (M.subTy (M.wk (M.wk σ I) A) B) (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) h'
        (M.subTy (M.wk σ I) X))) (M.p (M.subTy (M.wk σ I) A))) (M.subTy (M.wk σ I) X)),
    M.subTm (C.comp (M.reext (subTy_W σ I A B src h h').symm)
        (M.wk (M.wk σ I) (W I A B src h))) (fold I A B src h X alg ha) =
      fold (M.subTy σ I) (M.subTy (M.wk σ I) A) (M.subTy (M.wk (M.wk σ I) A) B)
        (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) h' (M.subTy (M.wk σ I) X)
        (M.subTm (M.wkArg P σ I A B src h h' X) alg) ha'

end CwF

end Cwf
