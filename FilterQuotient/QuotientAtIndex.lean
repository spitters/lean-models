/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.Weakening

/-!
# Two-variable contexts and quotients at one index

The operations at one index that `FilterQuotient.Quotient` needs: the second variable of a
two-variable context (`wkSelfTotal`, `proj2Total`), the weakening of such a context (`wk2Val`), and
`Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` along equations between their contexts (`QuotVal`,
`mkHomVal`, `liftVal`, `indVal`). The side conditions of `lift` and `ind` are the propositions
`liftDom` and `indDom`. Each law of quotients is the law of the factor. Transport along an equation of
types is the morphism `reext` between the two extensions (`compVal_reext`, `termInContext_reext`).
-/

namespace Cwf

universe u v w

namespace CwF

open Cat

variable {C : Cat.{u, v}} {N : CwF.{u, v, w} C}

/-! ## Two-variable contexts -/

variable (N) in
/-- The type of the second variable. -/
def wkSelfTotal {ℓ : Nat} (A : N.TypeInContext ℓ) : N.TypeInContext ℓ := ⟨N.extTotal A, N.wkSelf A.2⟩

variable (N) in
/-- The second projection `ext2 Γ A → ext Γ A`. -/
def proj2Total {ℓ : Nat} (A : N.TypeInContext ℓ) : C.Arrow := ⟨N.ext2 A.1 A.2, N.extTotal A, N.proj2 A.2⟩

variable (N) in
/-- The double weakening along the equation of the target and the context. -/
def wk2Val {ℓ : Nat} : (f : C.Arrow) → (A : N.TypeInContext ℓ) → f.2.1 = A.1 → C.Arrow
  | ⟨d, x, σ⟩, ⟨_, A⟩, rfl => ⟨N.ext2 d (N.subTy σ A), N.ext2 x A, N.wk2 σ A⟩

variable (N) in
/-- The double weakening of partial values. -/
def wk2Part {ℓ : Nat} (u : PartialValue C.Arrow) (a : PartialValue (N.TypeInContext ℓ)) : PartialValue C.Arrow :=
  PartialValue.bind₂ u a fun f A => ⟨f.2.1 = A.1, N.wk2Val f A⟩

theorem wk2Val_src {ℓ : Nat} :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (e : f.2.1 = A.1),
      (N.wk2Val f A e).1 = N.ext2 (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e).1
        (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e).2
  | ⟨_, _, _⟩, ⟨_, _⟩, rfl => rfl

theorem wk2Val_tgt {ℓ : Nat} :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (e : f.2.1 = A.1), (N.wk2Val f A e).2.1 = N.ext2 A.1 A.2
  | ⟨_, _, _⟩, ⟨_, _⟩, rfl => rfl

theorem wkSelfTotal_eq {ℓ : Nat} :
    ∀ (A : N.TypeInContext ℓ) (e : (N.pTotal A).2.1 = A.1),
      subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) (N.pTotal A) A e = N.wkSelfTotal A
  | ⟨_, _⟩, e => by
    cases e
    rfl

theorem subTyPart_pTotal_self {ℓ : Nat} (a : PartialValue (N.TypeInContext ℓ)) :
    N.subTyPart ℓ (PartialValue.map N.pTotal a) a = PartialValue.map N.wkSelfTotal a :=
  PartialValue.ext ⟨fun h => h.fst, fun h => ⟨h, h, rfl⟩⟩ fun h _ => wkSelfTotal_eq _ h.snd.snd

theorem pairVal_proj2 {ℓ : Nat} :
    ∀ (A : N.TypeInContext ℓ) (e : (N.pTotal (N.wkSelfTotal A)).2.1 = (N.pTotal A).1)
      (e1 : (N.qTotal (N.wkSelfTotal A)).1 = (compVal (N.pTotal (N.wkSelfTotal A)) (N.pTotal A) e).1)
      (e2 : (compVal (N.pTotal (N.wkSelfTotal A)) (N.pTotal A) e).2.1 = A.1)
      (h : N.tpTotal (N.qTotal (N.wkSelfTotal A)) =
        subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) (compVal (N.pTotal (N.wkSelfTotal A)) (N.pTotal A) e) A e2),
      N.pairVal (compVal (N.pTotal (N.wkSelfTotal A)) (N.pTotal A) e) (N.qTotal (N.wkSelfTotal A)) A e1 e2 h = N.proj2Total A
  | ⟨_, _⟩, e, e1, e2, _ => by
    cases e
    cases e1
    cases e2
    rfl

theorem tpTotal_qTotal_wkSelfTotal {ℓ : Nat} :
    ∀ (A : N.TypeInContext ℓ) (e : (N.pTotal (N.wkSelfTotal A)).2.1 = (N.pTotal A).1)
      (e2 : (compVal (N.pTotal (N.wkSelfTotal A)) (N.pTotal A) e).2.1 = A.1),
      N.tpTotal (N.qTotal (N.wkSelfTotal A)) =
        subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) (compVal (N.pTotal (N.wkSelfTotal A)) (N.pTotal A) e) A e2
  | ⟨Γ, A⟩, e, e2 => by
    cases e
    cases e2
    show (⟨N.ext2 Γ A, N.tp (N.q (N.wkSelf A))⟩ : N.TypeInContext ℓ) =
      ⟨N.ext2 Γ A, N.subTy (C.comp (N.p (N.wkSelf A)) (N.p A)) A⟩
    rw [N.tp_q_wkSelf]

/-- **The pairing that defines the second projection is the componentwise one.** -/
theorem pair_proj2Part {ℓ : Nat} (a : PartialValue (N.TypeInContext ℓ)) :
    N.pairPart (compPart (PartialValue.map N.pTotal (PartialValue.map N.wkSelfTotal a)) (PartialValue.map N.pTotal a)) (PartialValue.map N.qTotal (PartialValue.map N.wkSelfTotal a)) a =
      PartialValue.map N.proj2Total a := by
  refine PartialValue.ext ⟨fun h => h.snd.snd.fst, fun ha => ?_⟩ fun h _ => pairVal_proj2 _ h.fst.snd.snd
    h.snd.snd.snd.fst h.snd.snd.snd.snd.fst h.snd.snd.snd.snd.snd
  have e : (N.pTotal (N.wkSelfTotal (a.val ha))).2.1 = (N.pTotal (a.val ha)).1 := rfl
  have e1 := (compVal_src (N.pTotal (N.wkSelfTotal (a.val ha))) (N.pTotal (a.val ha)) e).symm
  have e2 : (compVal (N.pTotal (N.wkSelfTotal (a.val ha))) (N.pTotal (a.val ha)) e).2.1 = (a.val ha).1 :=
    compVal_tgt _ _ e
  exact ⟨⟨ha, ha, e⟩, ha, ha, e1, e2, tpTotal_qTotal_wkSelfTotal _ e e2⟩

theorem pairVal_wk2 {ℓ : Nat} :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (e : f.2.1 = A.1)
      (e' : (N.pTotal (N.wkSelfTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e))).2.1 =
        (N.wkVal f A e).1)
      (e1 : (N.qTotal (N.wkSelfTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e))).1 =
        (compVal (N.pTotal (N.wkSelfTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e))) (N.wkVal f A e) e').1)
      (e2 : (compVal (N.pTotal (N.wkSelfTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e)))
        (N.wkVal f A e) e').2.1 = (N.wkSelfTotal A).1)
      (h : N.tpTotal (N.qTotal (N.wkSelfTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e))) =
        subVal (N.Ty ℓ) (fun σ A => N.subTy σ A)
          (compVal (N.pTotal (N.wkSelfTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e))) (N.wkVal f A e) e')
          (N.wkSelfTotal A) e2),
      N.pairVal (compVal (N.pTotal (N.wkSelfTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e)))
        (N.wkVal f A e) e') (N.qTotal (N.wkSelfTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e)))
        (N.wkSelfTotal A) e1 e2 h = N.wk2Val f A e
  | ⟨_, _, _⟩, ⟨_, _⟩, rfl, e', e1, e2, _ => by
    cases e'
    cases e1
    cases e2
    rfl

theorem tpTotal_qTotal_wk2 {ℓ : Nat} :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (e : f.2.1 = A.1)
      (e' : (N.pTotal (N.wkSelfTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e))).2.1 =
        (N.wkVal f A e).1)
      (e2 : (compVal (N.pTotal (N.wkSelfTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e)))
        (N.wkVal f A e) e').2.1 = (N.wkSelfTotal A).1),
      N.tpTotal (N.qTotal (N.wkSelfTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e))) =
        subVal (N.Ty ℓ) (fun σ A => N.subTy σ A)
          (compVal (N.pTotal (N.wkSelfTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A e))) (N.wkVal f A e) e')
          (N.wkSelfTotal A) e2
  | ⟨d, _, σ⟩, ⟨_, A⟩, rfl, e', e2 => by
    cases e'
    cases e2
    show (⟨N.ext2 d (N.subTy σ A), N.tp (N.q (N.wkSelf (N.subTy σ A)))⟩ : N.TypeInContext ℓ) =
      ⟨N.ext2 d (N.subTy σ A), N.subTy (C.comp (N.p (N.wkSelf (N.subTy σ A))) (N.wk σ A)) (N.wkSelf A)⟩
    rw [N.tp_q_wk2]

/-- **The pairing that defines the double weakening is the componentwise one.** -/
theorem pair_wk2Part {ℓ : Nat} {u : PartialValue C.Arrow} {a : PartialValue (N.TypeInContext ℓ)}
    (Hu : PartialValue.map Arrow.tgt u = PartialValue.map Sigma.fst a) :
    N.pairPart (compPart (PartialValue.map N.pTotal (PartialValue.map N.wkSelfTotal (N.subTyPart ℓ u a))) (N.wkPart u a))
        (PartialValue.map N.qTotal (PartialValue.map N.wkSelfTotal (N.subTyPart ℓ u a))) (PartialValue.map N.wkSelfTotal a) = N.wk2Part u a := by
  obtain ⟨hd, hv⟩ := PartialValue.map_eq_iff.1 Hu
  refine PartialValue.ext ⟨fun h => ⟨h.fst.snd.fst.fst, h.snd.snd.fst, hv _ _⟩, fun h => ?_⟩
    fun _ _ => pairVal_wk2 _ _ _ _ _ _ _
  obtain ⟨hu, ha, e⟩ := h
  have e' : (N.pTotal (N.wkSelfTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) (u.val hu) (a.val ha) e))).2.1 =
      (N.wkVal (u.val hu) (a.val ha) e).1 := (wkVal_src _ _ e).symm
  have e1 := (compVal_src (N.pTotal (N.wkSelfTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) (u.val hu)
    (a.val ha) e))) (N.wkVal (u.val hu) (a.val ha) e) e').symm
  have e2 : (compVal (N.pTotal (N.wkSelfTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) (u.val hu) (a.val ha) e)))
      (N.wkVal (u.val hu) (a.val ha) e) e').2.1 = (N.wkSelfTotal (a.val ha)).1 :=
    (compVal_tgt _ _ e').trans (wkVal_tgt _ _ e)
  exact ⟨⟨⟨hu, ha, e⟩, ⟨hu, ha, e⟩, e'⟩, ⟨hu, ha, e⟩, ha, e1, e2, tpTotal_qTotal_wk2 _ _ _ _ e2⟩

/-! ## Casts along equations of types -/

theorem compVal_reext {ℓ : Nat} {a Δ c : C.Obj} {A B : N.Ty ℓ Δ} (h : A = B)
    (f : C.Hom a (N.ext Δ B)) (g : C.Hom (N.ext Δ A) c) (e : N.ext Δ B = N.ext Δ A) :
    compVal ⟨a, N.ext Δ B, f⟩ ⟨N.ext Δ A, c, g⟩ e =
      ⟨a, c, C.comp f (C.comp (N.reext h.symm) g)⟩ := by
  subst h
  cases e
  show (⟨a, c, C.comp f g⟩ : C.Arrow) = ⟨a, c, C.comp f (C.comp (N.reext rfl) g)⟩
  rw [N.reext_rfl, C.id_comp]

theorem termInContext_reext {ℓ k : Nat} {Δ : C.Obj} {A B : N.Ty ℓ Δ} (h : A = B) (t : N.Tm k (N.ext Δ B)) :
    (⟨N.ext Δ B, t⟩ : N.TermInContext k) = ⟨N.ext Δ A, N.subTm (N.reext h) t⟩ := by
  subst h
  rw [N.reext_rfl, N.subTm_id]

/-! ## Quotients -/

variable (Q : N.QuotF)

/-- `Quot` along the equation of the context of the relation. -/
def QuotVal {ℓ : Nat} : (A : N.TypeInContext ℓ) → (R : N.TypeInContext 0) → R.1 = N.ext2 A.1 A.2 → N.TypeInContext (max 1 ℓ)
  | ⟨Γ, A⟩, ⟨_, R⟩, rfl => ⟨Γ, Q.Quot A R⟩

/-- `Quot` of partial values. -/
def QuotPart {ℓ : Nat} (a : PartialValue (N.TypeInContext ℓ)) (r : PartialValue (N.TypeInContext 0)) : PartialValue (N.TypeInContext (max 1 ℓ)) :=
  PartialValue.bind₂ a r fun A R => ⟨R.1 = N.ext2 A.1 A.2, QuotVal Q A R⟩

/-- `Quot.mk` along the equation of the context of the relation. -/
def mkHomVal {ℓ : Nat} : (A : N.TypeInContext ℓ) → (R : N.TypeInContext 0) → R.1 = N.ext2 A.1 A.2 → C.Arrow
  | ⟨Γ, A⟩, ⟨_, R⟩, rfl => ⟨N.ext Γ A, N.ext Γ (Q.Quot A R), Q.mkHom A R⟩

/-- `Quot.mk` of partial values. -/
def mkHomPart {ℓ : Nat} (a : PartialValue (N.TypeInContext ℓ)) (r : PartialValue (N.TypeInContext 0)) : PartialValue C.Arrow :=
  PartialValue.bind₂ a r fun A R => ⟨R.1 = N.ext2 A.1 A.2, mkHomVal Q A R⟩

/-- The side conditions of `Quot.lift`: the typing of the function and its respect of the
relation. -/
def liftDom {ℓ k : Nat} : (A : N.TypeInContext ℓ) → (R : N.TypeInContext 0) → (X : N.TypeInContext k) → (f : N.TermInContext k) →
    R.1 = N.ext2 A.1 A.2 → X.1 = A.1 → f.1 = N.extTotal A → Prop
  | ⟨_, A⟩, ⟨_, R⟩, ⟨_, X⟩, ⟨_, f⟩, rfl, rfl, rfl =>
    N.tp f = N.subTy (N.p A) X ∧
      N.subTm (C.comp (N.p R) (N.proj1 A)) f = N.subTm (C.comp (N.p R) (N.proj2 A)) f

/-- `Quot.lift` along the equations of the contexts and its side conditions. -/
def liftVal {ℓ k : Nat} : (A : N.TypeInContext ℓ) → (R : N.TypeInContext 0) → (X : N.TypeInContext k) → (f : N.TermInContext k) →
    (eR : R.1 = N.ext2 A.1 A.2) → (eX : X.1 = A.1) → (ef : f.1 = N.extTotal A) →
    liftDom A R X f eR eX ef → N.TermInContext k
  | ⟨Γ, A⟩, ⟨_, R⟩, ⟨_, X⟩, ⟨_, f⟩, rfl, rfl, rfl, h => ⟨N.ext Γ (Q.Quot A R), Q.lift A R X f h.1 h.2⟩

/-- `Quot.lift` of partial values. -/
def liftPart {ℓ k : Nat} (a : PartialValue (N.TypeInContext ℓ)) (r : PartialValue (N.TypeInContext 0)) (x : PartialValue (N.TypeInContext k)) (f : PartialValue (N.TermInContext k)) :
    PartialValue (N.TermInContext k) :=
  PartialValue.bind₄ a r x f fun A R X f => ⟨∃ (eR : R.1 = N.ext2 A.1 A.2) (eX : X.1 = A.1)
    (ef : f.1 = N.extTotal A), liftDom A R X f eR eX ef,
    fun h => liftVal Q A R X f h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd⟩

/-- The side condition of `Quot.ind`. -/
def indDom {ℓ : Nat} : (A : N.TypeInContext ℓ) → (R : N.TypeInContext 0) → (P : N.TypeInContext 0) → (h : N.TermInContext 0) →
    (eR : R.1 = N.ext2 A.1 A.2) → P.1 = N.extTotal (QuotVal Q A R eR) → h.1 = N.extTotal A → Prop
  | ⟨_, A⟩, ⟨_, R⟩, ⟨_, P⟩, ⟨_, h⟩, rfl, rfl, rfl => N.tp h = N.subTy (Q.mkHom A R) P

/-- `Quot.ind` along the equations of the contexts and its side condition. -/
def indVal {ℓ : Nat} : (A : N.TypeInContext ℓ) → (R : N.TypeInContext 0) → (P : N.TypeInContext 0) → (h : N.TermInContext 0) →
    (eR : R.1 = N.ext2 A.1 A.2) → (eP : P.1 = N.extTotal (QuotVal Q A R eR)) →
    (eh : h.1 = N.extTotal A) → indDom Q A R P h eR eP eh → N.TermInContext 0
  | ⟨Γ, A⟩, ⟨_, R⟩, ⟨_, P⟩, ⟨_, h⟩, rfl, rfl, rfl, hh => ⟨N.ext Γ (Q.Quot A R), Q.ind A R P h hh⟩

/-- `Quot.ind` of partial values. -/
def indPart {ℓ : Nat} (a : PartialValue (N.TypeInContext ℓ)) (r : PartialValue (N.TypeInContext 0)) (p : PartialValue (N.TypeInContext 0)) (h : PartialValue (N.TermInContext 0)) :
    PartialValue (N.TermInContext 0) :=
  PartialValue.bind₄ a r p h fun A R P h => ⟨∃ (eR : R.1 = N.ext2 A.1 A.2) (eP : P.1 = N.extTotal (QuotVal Q A R eR))
    (eh : h.1 = N.extTotal A), indDom Q A R P h eR eP eh,
    fun hd => indVal Q A R P h hd.fst hd.snd.fst hd.snd.snd.fst hd.snd.snd.snd⟩

variable {Q}

/-! ## Laws of the values -/

section Values

variable {ℓ k : Nat}

theorem QuotVal_fst : ∀ (A : N.TypeInContext ℓ) (R : N.TypeInContext 0) (e : R.1 = N.ext2 A.1 A.2),
    (QuotVal Q A R e).1 = A.1
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem mkHomVal_src : ∀ (A : N.TypeInContext ℓ) (R : N.TypeInContext 0) (e : R.1 = N.ext2 A.1 A.2),
    (mkHomVal Q A R e).1 = N.extTotal A
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem mkHomVal_tgt : ∀ (A : N.TypeInContext ℓ) (R : N.TypeInContext 0) (e : R.1 = N.ext2 A.1 A.2),
    (mkHomVal Q A R e).2.1 = N.extTotal (QuotVal Q A R e)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem liftVal_fst : ∀ (A : N.TypeInContext ℓ) (R : N.TypeInContext 0) (X : N.TypeInContext k) (f : N.TermInContext k)
    (eR : R.1 = N.ext2 A.1 A.2) (eX : X.1 = A.1) (ef : f.1 = N.extTotal A)
    (h : liftDom A R X f eR eX ef), (liftVal Q A R X f eR eX ef h).1 = N.extTotal (QuotVal Q A R eR)
  | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, rfl, rfl, rfl, _ => rfl

theorem indVal_fst : ∀ (A : N.TypeInContext ℓ) (R : N.TypeInContext 0) (P : N.TypeInContext 0) (h : N.TermInContext 0)
    (eR : R.1 = N.ext2 A.1 A.2) (eP : P.1 = N.extTotal (QuotVal Q A R eR)) (eh : h.1 = N.extTotal A)
    (hh : indDom Q A R P h eR eP eh), (indVal Q A R P h eR eP eh hh).1 = N.extTotal (QuotVal Q A R eR)
  | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, rfl, rfl, rfl, _ => rfl

theorem subVal_QuotVal :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (R : N.TypeInContext 0) (e : R.1 = N.ext2 A.1 A.2)
      (e' : f.2.1 = (QuotVal Q A R e).1) (eA : f.2.1 = A.1) (eR : (N.wk2Val f A eA).2.1 = R.1)
      (e3 : (subVal (N.Ty 0) (fun σ A => N.subTy σ A) (N.wk2Val f A eA) R eR).1 =
        N.ext2 (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA).1
          (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA).2),
      subVal (N.Ty (max 1 ℓ)) (fun σ A => N.subTy σ A) f (QuotVal Q A R e) e' =
        QuotVal Q (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA)
          (subVal (N.Ty 0) (fun σ A => N.subTy σ A) (N.wk2Val f A eA) R eR) e3
  | ⟨d, _, σ⟩, ⟨_, A⟩, ⟨_, R⟩, rfl, e', rfl, eR, e3 => by
    cases e'
    cases eR
    cases e3
    show (⟨d, N.subTy σ (Q.Quot A R)⟩ : N.TypeInContext (max 1 ℓ)) =
      ⟨d, Q.Quot (N.subTy σ A) (N.subTy (N.wk2 σ A) R)⟩
    rw [Q.subTy_Quot]

theorem compVal_mkHomVal_pTotal :
    ∀ (A : N.TypeInContext ℓ) (R : N.TypeInContext 0) (e : R.1 = N.ext2 A.1 A.2)
      (e' : (mkHomVal Q A R e).2.1 = (N.pTotal (QuotVal Q A R e)).1),
      compVal (mkHomVal Q A R e) (N.pTotal (QuotVal Q A R e)) e' = N.pTotal A
  | ⟨Γ, A⟩, ⟨_, R⟩, rfl, e' => by
    cases e'
    show (⟨N.ext Γ A, Γ, C.comp (Q.mkHom A R) (N.p (Q.Quot A R))⟩ : C.Arrow) = ⟨N.ext Γ A, Γ, N.p A⟩
    rw [Q.mkHom_p]

theorem soundVal :
    ∀ (A : N.TypeInContext ℓ) (R : N.TypeInContext 0) (e : R.1 = N.ext2 A.1 A.2)
      (e1 : (N.pTotal (N.wkSelfTotal A)).2.1 = (mkHomVal Q A R e).1)
      (e2 : (N.pTotal R).2.1 = (compVal (N.pTotal (N.wkSelfTotal A)) (mkHomVal Q A R e) e1).1)
      (e3 : (N.proj2Total A).2.1 = (mkHomVal Q A R e).1)
      (e4 : (N.pTotal R).2.1 = (compVal (N.proj2Total A) (mkHomVal Q A R e) e3).1),
      compVal (N.pTotal R) (compVal (N.pTotal (N.wkSelfTotal A)) (mkHomVal Q A R e) e1) e2 =
        compVal (N.pTotal R) (compVal (N.proj2Total A) (mkHomVal Q A R e) e3) e4
  | ⟨Γ, A⟩, ⟨_, R⟩, rfl, e1, e2, e3, e4 => by
    cases e1
    cases e2
    cases e3
    cases e4
    show (⟨N.ext (N.ext2 Γ A) R, N.ext Γ (Q.Quot A R),
      C.comp (N.p R) (C.comp (N.proj1 A) (Q.mkHom A R))⟩ : C.Arrow) =
      ⟨N.ext (N.ext2 Γ A) R, N.ext Γ (Q.Quot A R),
        C.comp (N.p R) (C.comp (N.proj2 A) (Q.mkHom A R))⟩
    rw [Q.sound]

theorem liftDom_of :
    ∀ (A : N.TypeInContext ℓ) (R : N.TypeInContext 0) (X : N.TypeInContext k) (f : N.TermInContext k) (eR : R.1 = N.ext2 A.1 A.2)
      (eX : X.1 = A.1) (ef : f.1 = N.extTotal A) (e0 : (N.pTotal A).2.1 = X.1)
      (_ : N.tpTotal f = subVal (N.Ty k) (fun σ A => N.subTy σ A) (N.pTotal A) X e0)
      (e1 : (N.pTotal R).2.1 = (N.pTotal (N.wkSelfTotal A)).1)
      (e2 : (compVal (N.pTotal R) (N.pTotal (N.wkSelfTotal A)) e1).2.1 = f.1)
      (e3 : (N.pTotal R).2.1 = (N.proj2Total A).1)
      (e4 : (compVal (N.pTotal R) (N.proj2Total A) e3).2.1 = f.1),
      subVal (N.Tm k) (fun σ t => N.subTm σ t) (compVal (N.pTotal R) (N.pTotal (N.wkSelfTotal A)) e1) f e2 =
        subVal (N.Tm k) (fun σ t => N.subTm σ t) (compVal (N.pTotal R) (N.proj2Total A) e3) f e4 →
      liftDom A R X f eR eX ef
  | ⟨Γ, A⟩, ⟨_, R⟩, ⟨_, X⟩, ⟨_, f⟩, rfl, rfl, rfl, e0, hf, e1, e2, e3, e4, hr => by
    cases e0
    cases e1
    cases e2
    cases e3
    cases e4
    exact ⟨sigma_eq_snd hf, sigma_eq_snd hr⟩

theorem tpTotal_liftVal :
    ∀ (A : N.TypeInContext ℓ) (R : N.TypeInContext 0) (X : N.TypeInContext k) (f : N.TermInContext k) (eR : R.1 = N.ext2 A.1 A.2)
      (eX : X.1 = A.1) (ef : f.1 = N.extTotal A) (h : liftDom A R X f eR eX ef)
      (e : (N.pTotal (QuotVal Q A R eR)).2.1 = X.1),
      N.tpTotal (liftVal Q A R X f eR eX ef h) =
        subVal (N.Ty k) (fun σ A => N.subTy σ A) (N.pTotal (QuotVal Q A R eR)) X e
  | ⟨Γ, A⟩, ⟨_, R⟩, ⟨_, X⟩, ⟨_, f⟩, rfl, rfl, rfl, h, e => by
    cases e
    show (⟨N.ext Γ (Q.Quot A R), N.tp (Q.lift A R X f h.1 h.2)⟩ : N.TypeInContext k) =
      ⟨N.ext Γ (Q.Quot A R), N.subTy (N.p (Q.Quot A R)) X⟩
    rw [Q.tp_lift]

theorem subVal_mkHomVal_liftVal :
    ∀ (A : N.TypeInContext ℓ) (R : N.TypeInContext 0) (X : N.TypeInContext k) (f : N.TermInContext k) (eR : R.1 = N.ext2 A.1 A.2)
      (eX : X.1 = A.1) (ef : f.1 = N.extTotal A) (h : liftDom A R X f eR eX ef)
      (e : (mkHomVal Q A R eR).2.1 = (liftVal Q A R X f eR eX ef h).1),
      subVal (N.Tm k) (fun σ t => N.subTm σ t) (mkHomVal Q A R eR) (liftVal Q A R X f eR eX ef h) e = f
  | ⟨Γ, A⟩, ⟨_, R⟩, ⟨_, X⟩, ⟨_, f⟩, rfl, rfl, rfl, h, e => by
    cases e
    show (⟨N.ext Γ A, N.subTm (Q.mkHom A R) (Q.lift A R X f h.1 h.2)⟩ : N.TermInContext k) = ⟨N.ext Γ A, f⟩
    rw [Q.lift_mk]

theorem tpTotal_indVal :
    ∀ (A : N.TypeInContext ℓ) (R : N.TypeInContext 0) (P : N.TypeInContext 0) (h : N.TermInContext 0) (eR : R.1 = N.ext2 A.1 A.2)
      (eP : P.1 = N.extTotal (QuotVal Q A R eR)) (eh : h.1 = N.extTotal A) (hh : indDom Q A R P h eR eP eh),
      N.tpTotal (indVal Q A R P h eR eP eh hh) = P := by
  rintro ⟨Γ, A⟩ ⟨ΓR, R⟩ ⟨ΓP, P⟩ ⟨Γh, h⟩ eR eP eh hh
  cases eR
  cases eP
  cases eh
  exact congrArg (Sigma.mk _) (Q.tp_ind A R P h hh)

theorem indDom_of :
    ∀ (A : N.TypeInContext ℓ) (R : N.TypeInContext 0) (P : N.TypeInContext 0) (h : N.TermInContext 0) (eR : R.1 = N.ext2 A.1 A.2)
      (eP : P.1 = N.extTotal (QuotVal Q A R eR)) (eh : h.1 = N.extTotal A)
      (e : (mkHomVal Q A R eR).2.1 = P.1),
      N.tpTotal h = subVal (N.Ty 0) (fun σ A => N.subTy σ A) (mkHomVal Q A R eR) P e →
      indDom Q A R P h eR eP eh
  | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, rfl, rfl, rfl, e, hh => by
    cases e
    exact sigma_eq_snd hh

theorem mkHom_wkVal :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (R : N.TypeInContext 0) (e : R.1 = N.ext2 A.1 A.2) (eA : f.2.1 = A.1)
      (eR : (N.wk2Val f A eA).2.1 = R.1)
      (e3 : (subVal (N.Ty 0) (fun σ A => N.subTy σ A) (N.wk2Val f A eA) R eR).1 =
        N.ext2 (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA).1
          (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA).2)
      (eQ : f.2.1 = (QuotVal Q A R e).1)
      (e5 : (mkHomVal Q (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA)
        (subVal (N.Ty 0) (fun σ A => N.subTy σ A) (N.wk2Val f A eA) R eR) e3).2.1 =
          (N.wkVal f (QuotVal Q A R e) eQ).1)
      (e6 : (N.wkVal f A eA).2.1 = (mkHomVal Q A R e).1),
      compVal (mkHomVal Q (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA)
        (subVal (N.Ty 0) (fun σ A => N.subTy σ A) (N.wk2Val f A eA) R eR) e3)
        (N.wkVal f (QuotVal Q A R e) eQ) e5 =
      compVal (N.wkVal f A eA) (mkHomVal Q A R e) e6
  | ⟨d, _, σ⟩, ⟨_, A⟩, ⟨_, R⟩, rfl, rfl, eR, e3, eQ, e5, e6 => by
    cases eR
    cases e3
    cases eQ
    cases e6
    refine (compVal_reext (Q.subTy_Quot σ A R) _ _ e5).trans ?_
    show (⟨N.ext d (N.subTy σ A), N.ext _ (Q.Quot A R), C.comp (Q.mkHom (N.subTy σ A)
      (N.subTy (N.wk2 σ A) R)) (C.comp (N.reext (Q.subTy_Quot σ A R).symm)
        (N.wk σ (Q.Quot A R)))⟩ : C.Arrow) =
      ⟨N.ext d (N.subTy σ A), N.ext _ (Q.Quot A R), C.comp (N.wk σ A) (Q.mkHom A R)⟩
    rw [Q.mkHom_wk]

theorem subVal_liftVal :
    ∀ (f : C.Arrow) (A : N.TypeInContext ℓ) (R : N.TypeInContext 0) (X : N.TypeInContext k) (t : N.TermInContext k)
      (e : R.1 = N.ext2 A.1 A.2) (eX : X.1 = A.1) (et : t.1 = N.extTotal A)
      (h : liftDom A R X t e eX et) (eQ : f.2.1 = (QuotVal Q A R e).1)
      (e' : (N.wkVal f (QuotVal Q A R e) eQ).2.1 = (liftVal Q A R X t e eX et h).1)
      (eA : f.2.1 = A.1) (eR : (N.wk2Val f A eA).2.1 = R.1) (eX' : f.2.1 = X.1)
      (et' : (N.wkVal f A eA).2.1 = t.1)
      (eR'' : (subVal (N.Ty 0) (fun σ A => N.subTy σ A) (N.wk2Val f A eA) R eR).1 =
        N.ext2 (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA).1
          (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA).2)
      (eX'' : (subVal (N.Ty k) (fun σ A => N.subTy σ A) f X eX').1 =
        (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA).1)
      (et'' : (subVal (N.Tm k) (fun σ t => N.subTm σ t) (N.wkVal f A eA) t et').1 =
        N.extTotal (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA))
      (h'' : liftDom (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA)
        (subVal (N.Ty 0) (fun σ A => N.subTy σ A) (N.wk2Val f A eA) R eR)
        (subVal (N.Ty k) (fun σ A => N.subTy σ A) f X eX')
        (subVal (N.Tm k) (fun σ t => N.subTm σ t) (N.wkVal f A eA) t et') eR'' eX'' et''),
      subVal (N.Tm k) (fun σ t => N.subTm σ t) (N.wkVal f (QuotVal Q A R e) eQ)
        (liftVal Q A R X t e eX et h) e' =
      liftVal Q (subVal (N.Ty ℓ) (fun σ A => N.subTy σ A) f A eA)
        (subVal (N.Ty 0) (fun σ A => N.subTy σ A) (N.wk2Val f A eA) R eR)
        (subVal (N.Ty k) (fun σ A => N.subTy σ A) f X eX')
        (subVal (N.Tm k) (fun σ t => N.subTm σ t) (N.wkVal f A eA) t et') eR'' eX'' et'' h''
  | ⟨d, _, σ⟩, ⟨_, A⟩, ⟨_, R⟩, ⟨_, X⟩, ⟨_, t⟩, rfl, rfl, rfl, h, eQ, e', rfl, eR, eX', et',
      eR'', eX'', et'', h'' => by
    cases eQ
    cases e'
    cases eR
    cases eX'
    cases et'
    cases eR''
    cases eX''
    cases et''
    refine (termInContext_reext (Q.subTy_Quot σ A R).symm _).trans ?_
    show (⟨N.ext d (Q.Quot (N.subTy σ A) (N.subTy (N.wk2 σ A) R)),
      N.subTm (N.reext (Q.subTy_Quot σ A R).symm)
        (N.subTm (N.wk σ (Q.Quot A R)) (Q.lift A R X t h.1 h.2))⟩ : N.TermInContext k) =
      ⟨N.ext d (Q.Quot (N.subTy σ A) (N.subTy (N.wk2 σ A) R)),
        Q.lift (N.subTy σ A) (N.subTy (N.wk2 σ A) R) (N.subTy σ X) (N.subTm (N.wk σ A) t)
          h''.1 h''.2⟩
    rw [← N.subTm_comp, Q.subTm_lift]

end Values

end CwF

end Cwf
