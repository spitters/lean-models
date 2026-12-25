/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullRulesPi

/-!
# Soundness of the structural rules in a full model

`var`, `symm`, `trans`, `defeqDF`, `proofIrrel`, `zeta`, the coherence rules of annotations `annCoh`, `annCohSig`,
`annCohQ`, and the rules of the core `wkDF`, `instDF`, `ctxConv`, `substDF`: each rule takes the interpretations of its
premises to the interpretation of its conclusion.

The last four rules change the context. They are instances of one transport (`InterpEl.transport`,
`InterpTy.transport`): a map `F` of the valid valuations of the new context to valid valuations of the old one, such
that the new terms denote at `ρ` what the old terms denote at `F ρ` (`Pres`).
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

/-! ## Skeletons -/

/-- On pure terms with `Σ` the skeleton with quotients is the skeleton with `Σ` (`TypeTheory.skelQ_of_pureSig`,
proved here without axioms). -/
theorem skelQ_eq_skelSig {k : Nat} (x : Tm k) : x.pureSig = true → x.skelQ = x.skelSig := by
  induction x with
  | var i => intro _; rfl
  | sort l => intro _; rfl
  | pi l₁ l₂ A B ihA ihB =>
    intro h
    have hp : (A.pureSig && B.pureSig) = true := h
    show Tm.pi l₁ l₂ A.skelQ B.skelQ = Tm.pi l₁ l₂ A.skelSig B.skelSig
    rw [ihA (band_left hp), ihB (band_right hp)]
  | lam l₁ l₂ A B b ihA ihB ihb =>
    intro h
    have hp : (A.pureSig && B.pureSig && b.pureSig) = true := h
    show Tm.lam l₁ l₂ A.skelQ (.sort 0) b.skelQ = Tm.lam l₁ l₂ A.skelSig (.sort 0) b.skelSig
    rw [ihA (band_left (band_left hp)), ihb (band_right hp)]
  | app l₁ l₂ A B f a ihA ihB ihf iha =>
    intro h
    have hp : (A.pureSig && B.pureSig && f.pureSig && a.pureSig) = true := h
    show Tm.app l₁ l₂ (.sort 0) (.sort 0) f.skelQ a.skelQ = Tm.app l₁ l₂ (.sort 0) (.sort 0) f.skelSig a.skelSig
    rw [ihf (band_right (band_left hp)), iha (band_right hp)]
  | nat => intro _; rfl
  | zero => intro _; rfl
  | succ e ihe =>
    intro h
    have hp : e.pureSig = true := h
    show Tm.succ e.skelQ = Tm.succ e.skelSig
    rw [ihe hp]
  | natRec l C z s e ihC ihz ihs ihe =>
    intro h
    have hp : (C.pureSig && z.pureSig && s.pureSig && e.pureSig) = true := h
    show Tm.natRec l C.skelQ z.skelQ s.skelQ e.skelQ = Tm.natRec l C.skelSig z.skelSig s.skelSig e.skelSig
    rw [ihC (band_left (band_left (band_left hp))), ihz (band_right (band_left (band_left hp))),
      ihs (band_right (band_left hp)), ihe (band_right hp)]
  | letE A v b ihA ihv ihb =>
    intro h
    have hp : (A.pureSig && v.pureSig && b.pureSig) = true := h
    show Tm.letE A.skelQ v.skelQ b.skelQ = Tm.letE A.skelSig v.skelSig b.skelSig
    rw [ihA (band_left (band_left hp)), ihv (band_right (band_left hp)), ihb (band_right hp)]
  | eq l A a b ihA iha ihb =>
    intro h
    have hp : (A.pureSig && a.pureSig && b.pureSig) = true := h
    show Tm.eq l A.skelQ a.skelQ b.skelQ = Tm.eq l A.skelSig a.skelSig b.skelSig
    rw [ihA (band_left (band_left hp)), iha (band_right (band_left hp)), ihb (band_right hp)]
  | refl l A a ihA iha =>
    intro h
    have hp : (A.pureSig && a.pureSig) = true := h
    show Tm.refl l A.skelQ a.skelQ = Tm.refl l A.skelSig a.skelSig
    rw [ihA (band_left hp), iha (band_right hp)]
  | eqRec l₁ l A a C r b q ihA iha ihC ihr ihb ihq =>
    intro h
    have hp : (C.pureSig && r.pureSig && b.pureSig && q.pureSig) = true := h
    show Tm.eqRec l₁ l (.sort 0) (.sort 0) C.skelQ r.skelQ b.skelQ q.skelQ =
      Tm.eqRec l₁ l (.sort 0) (.sort 0) C.skelSig r.skelSig b.skelSig q.skelSig
    rw [ihC (band_left (band_left (band_left hp))), ihr (band_right (band_left (band_left hp))),
      ihb (band_right (band_left hp)), ihq (band_right hp)]
  | sig l₁ l₂ A B ihA ihB =>
    intro h
    have hp : (A.pureSig && B.pureSig) = true := h
    show Tm.sig l₁ l₂ A.skelQ B.skelQ = Tm.sig l₁ l₂ A.skelSig B.skelSig
    rw [ihA (band_left hp), ihB (band_right hp)]
  | pair l₁ l₂ A B a b ihA ihB iha ihb =>
    intro h
    have hp : (A.pureSig && B.pureSig && a.pureSig && b.pureSig) = true := h
    show Tm.pair l₁ l₂ A.skelQ B.skelQ a.skelQ b.skelQ = Tm.pair l₁ l₂ A.skelSig B.skelSig a.skelSig b.skelSig
    rw [ihA (band_left (band_left (band_left hp))), ihB (band_right (band_left (band_left hp))),
      iha (band_right (band_left hp)), ihb (band_right hp)]
  | fst l₁ l₂ A B e ihA ihB ihe =>
    intro h
    have hp : (A.pureSig && B.pureSig && e.pureSig) = true := h
    show Tm.fst l₁ l₂ A.skelQ B.skelQ e.skelQ = Tm.fst l₁ l₂ A.skelSig B.skelSig e.skelSig
    rw [ihA (band_left (band_left hp)), ihB (band_right (band_left hp)), ihe (band_right hp)]
  | snd l₁ l₂ A B e ihA ihB ihe =>
    intro h
    have hp : (A.pureSig && B.pureSig && e.pureSig) = true := h
    show Tm.snd l₁ l₂ A.skelQ B.skelQ e.skelQ = Tm.snd l₁ l₂ A.skelSig B.skelSig e.skelSig
    rw [ihA (band_left (band_left hp)), ihB (band_right (band_left hp)), ihe (band_right hp)]
  | quot l A r _ _ => intro h; cases (show false = true from h)
  | quotMk l A r a _ _ _ => intro h; cases (show false = true from h)
  | quotSound l A r a b q _ _ _ _ _ => intro h; cases (show false = true from h)
  | quotLift l l₂ A r B f g q _ _ _ _ _ _ => intro h; cases (show false = true from h)
  | quotInd l A r β g q _ _ _ _ _ => intro h; cases (show false = true from h)
  | sum l A B ihA ihB =>
    intro h
    have hp : (A.pureSig && B.pureSig) = true := h
    show Tm.sum l A.skelQ B.skelQ = Tm.sum l A.skelSig B.skelSig
    rw [ihA (band_left hp), ihB (band_right hp)]
  | inl l A B a ihA ihB iha =>
    intro h
    have hp : (A.pureSig && B.pureSig && a.pureSig) = true := h
    show Tm.inl l A.skelQ B.skelQ a.skelQ = Tm.inl l A.skelSig B.skelSig a.skelSig
    rw [ihA (band_left (band_left hp)), ihB (band_right (band_left hp)), iha (band_right hp)]
  | inr l A B a ihA ihB iha =>
    intro h
    have hp : (A.pureSig && B.pureSig && a.pureSig) = true := h
    show Tm.inr l A.skelQ B.skelQ a.skelQ = Tm.inr l A.skelSig B.skelSig a.skelSig
    rw [ihA (band_left (band_left hp)), ihB (band_right (band_left hp)), iha (band_right hp)]
  | sumRec l l' A B C c₁ c₂ e ihA ihB ihC ih₁ ih₂ ihe =>
    intro h
    have hp : (A.pureSig && B.pureSig && C.pureSig && c₁.pureSig && c₂.pureSig && e.pureSig) = true := h
    show Tm.sumRec l l' A.skelQ B.skelQ C.skelQ c₁.skelQ c₂.skelQ e.skelQ =
      Tm.sumRec l l' A.skelSig B.skelSig C.skelSig c₁.skelSig c₂.skelSig e.skelSig
    rw [ihA (band_left (band_left (band_left (band_left (band_left hp))))),
      ihB (band_right (band_left (band_left (band_left (band_left hp))))),
      ihC (band_right (band_left (band_left (band_left hp)))), ih₁ (band_right (band_left (band_left hp))),
      ih₂ (band_right (band_left hp)), ihe (band_right hp)]
  | unit l => intro _; rfl
  | star l => intro _; rfl

/-! ## Valuations of an extended context -/

/-- The type of a code related to a code that a term denotes. -/
theorem denotesTy_of_tyRel {m : Nat} {t : Tm m} {p : K.P} {ρ : Valuation M.C p m} {v w : TyVal M.C p}
    (h : DenotesTy M t p ρ v.1 v.2) (r : TyRel M.C v w) : DenotesTy M t p ρ w.1 w.2 := by
  obtain ⟨ℓ, T⟩ := v
  obtain ⟨ℓ', T'⟩ := w
  obtain ⟨e, c⟩ := r
  change ℓ = ℓ' at e
  subst e
  exact tyW_closed h c

/-- A valuation related to a valid valuation is valid. -/
theorem valid_resp {m : Nat} {Γ : Ctx m} {p : K.P} {ρ ρ' : Valuation M.C p m} (hρ : ValuationRel ρ ρ')
    (h : Valid M Γ p ρ) : Valid M Γ p ρ' :=
  fun i => denotesTy_of_valueRel (denotesTy_resp_env hρ (h i)) (hρ i)

/-- The valuation of the variables before the innermost one. -/
def tailV {m : Nat} {p : K.P} (ρ : Valuation M.C p (m + 1)) : Valuation M.C p m := fun i => ρ i.succ

/-- A valuation is the extension of its tail by its value at the innermost variable. -/
theorem valuationRel_tail {m : Nat} {p : K.P} (ρ : Valuation M.C p (m + 1)) :
    ValuationRel ρ (extendValuation (tailV ρ) (ρ fz)) :=
  fcases (α := fun i => ValueRel M.C (ρ i) (extendValuation (tailV ρ) (ρ fz) i)) (valueRel_refl _)
    (fun _ => valueRel_refl _)

theorem valid_tail {m : Nat} {Γ : Ctx m} {A : Tm m} {p : K.P} {ρ : Valuation M.C p (m + 1)}
    (h : Valid M (Γ.snoc A) p ρ) : Valid M Γ p (tailV ρ) :=
  fun j => (denotesTy_wk (Γ.get j) (tailV ρ) (ρ fz)).mp (denotesTy_resp_env (valuationRel_tail ρ) (h j.succ))

theorem valid_head {m : Nat} {Γ : Ctx m} {A : Tm m} {p : K.P} {ρ : Valuation M.C p (m + 1)}
    (h : Valid M (Γ.snoc A) p ρ) : DenotesTy M A p (tailV ρ) (ρ fz).1 (ρ fz).2.1 :=
  (denotesTy_wk A (tailV ρ) (ρ fz)).mp (denotesTy_resp_env (valuationRel_tail ρ) (h fz))

theorem valid_of_tail {m : Nat} {Γ : Ctx m} {A : Tm m} {p : K.P} {ρ : Valuation M.C p (m + 1)}
    (h : Valid M Γ p (tailV ρ)) (hA : DenotesTy M A p (tailV ρ) (ρ fz).1 (ρ fz).2.1) :
    Valid M (Γ.snoc A) p ρ :=
  valid_resp (valuationRel_symm (valuationRel_tail ρ)) (valid_ext h hA)

/-! ## Transport along a map of valid valuations -/

/-- The term `e'` denotes at a valuation `ρ` what `e` denotes at `F ρ`. -/
def Pres {m m' : Nat} {Δ : Ctx m'}
    (F : (p : K.P) → (ρ : Valuation M.C p m') → Valid M Δ p ρ → Valuation M.C p m) (e : Tm m) (e' : Tm m') : Prop :=
  ∀ (p : K.P) (ρ : Valuation M.C p m') (h : Valid M Δ p ρ),
    (∀ (ℓ : Nat) (T : (M.C.S p).U ℓ) (a : (M.C.S p).El T),
      Denotes M e' p ρ ℓ T a ↔ Denotes M e p (F p ρ h) ℓ T a) ∧
    (∀ (ℓ : Nat) (T : (M.C.S p).U ℓ), DenotesTy M e' p ρ ℓ T ↔ DenotesTy M e p (F p ρ h) ℓ T)

/-- Transport of a judgement of elements. -/
def InterpEl.transport {m m' : Nat} {Γ : Ctx m} {Δ : Ctx m'} {x y t : Tm m} {x' y' t' : Tm m'}
    (F : (p : K.P) → (ρ : Valuation M.C p m') → Valid M Δ p ρ → Valuation M.C p m)
    (hF : ∀ p ρ h, Valid M Γ p (F p ρ h)) (hx : Pres F x x') (hy : Pres F y y') (ht : Pres F t t')
    (s : InterpEl M Γ x y t) : InterpEl M Δ x' y' t' where
  val₁ p ρ h := s.val₁ p (F p ρ h) (hF p ρ h)
  val₂ p ρ h := s.val₂ p (F p ρ h) (hF p ρ h)
  den₁ p ρ h := ((hx p ρ h).1 _ _ _).mpr (s.den₁ p (F p ρ h) (hF p ρ h))
  den₂ p ρ h := ((hy p ρ h).1 _ _ _).mpr (s.den₂ p (F p ρ h) (hF p ρ h))
  rel p ρ h := s.rel p (F p ρ h) (hF p ρ h)
  ty p ρ h := ((ht p ρ h).2 _ _).mpr (s.ty p (F p ρ h) (hF p ρ h))

/-- Transport of a judgement of types. -/
def InterpTy.transport {m m' : Nat} {Γ : Ctx m} {Δ : Ctx m'} {x y : Tm m} {x' y' : Tm m'} {l : Nat}
    (F : (p : K.P) → (ρ : Valuation M.C p m') → Valid M Δ p ρ → Valuation M.C p m)
    (hF : ∀ p ρ h, Valid M Γ p (F p ρ h)) (hx : Pres F x x') (hy : Pres F y y')
    (s : InterpTy M Γ x y l) : InterpTy M Δ x' y' l where
  code₁ p ρ h := s.code₁ p (F p ρ h) (hF p ρ h)
  code₂ p ρ h := s.code₂ p (F p ρ h) (hF p ρ h)
  den₁ p ρ h := ((hx p ρ h).2 _ _).mpr (s.den₁ p (F p ρ h) (hF p ρ h))
  den₂ p ρ h := ((hy p ρ h).2 _ _).mpr (s.den₂ p (F p ρ h) (hF p ρ h))
  rel p ρ h := s.rel p (F p ρ h) (hF p ρ h)

/-! ## The value of a term to extend a valuation -/

variable {m : Nat} {Γ : Ctx m}

/-- **The value of the first side of a judgement**: its element; for a judgement of types of a level below `n`, the
element of the universe that stands for its code. -/
def Interp.val {e₁ e₂ t : Tm m} : Interp M Γ e₁ e₂ t → (∀ l, t = .sort l → l < n) → (p : K.P) →
    (ρ : Valuation M.C p m) → Valid M Γ p ρ → Value M.C p
  | .el s, _, p, ρ, h => s.val₁ p ρ h
  | .ty (l := l) s, ht, p, ρ, h => ⟨l + 1, M.univ.univ p l (ht l rfl), M.univ.univIn (ht l rfl) (s.code₁ p ρ h)⟩

theorem Interp.den_val {e₁ e₂ t : Tm m} (s : Interp M Γ e₁ e₂ t) (ht : ∀ l, t = .sort l → l < n) (p : K.P)
    (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    Denotes M e₁ p ρ (s.val ht p ρ h).1 (s.val ht p ρ h).2.1 (s.val ht p ρ h).2.2 := by
  cases s with
  | el s => exact s.den₁ p ρ h
  | ty s => exact elW_of_tyW (ht _ rfl) (s.den₁ p ρ h)

theorem Interp.ty_val {e₁ e₂ t : Tm m} (s : Interp M Γ e₁ e₂ t) (ht : ∀ l, t = .sort l → l < n) (p : K.P)
    (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    DenotesTy M t p ρ (s.val ht p ρ h).1 (s.val ht p ρ h).2.1 := by
  cases s with
  | el s => exact s.ty p ρ h
  | ty s => exact denotesTy_sort_intro (ht _ rfl) p ρ

/-! ## The rules -/

/-- `Der.var`. -/
def var (i : Fin m) : Interp M Γ (.var i) (.var i) (Γ.get i) :=
  .el
    { val₁ := fun _ ρ _ => ρ i
      val₂ := fun _ ρ _ => ρ i
      den₁ := fun p ρ _ => Or.inl (cl_of (rfl : Canon M (.var i) p ρ _))
      den₂ := fun p ρ _ => Or.inl (cl_of (rfl : Canon M (.var i) p ρ _))
      rel := fun _ ρ _ => valueRel_refl (ρ i)
      ty := fun _ _ h => h i }

/-- `Der.symm`. -/
def symm {e₁ e₂ t : Tm m} : Interp M Γ e₁ e₂ t → Interp M Γ e₂ e₁ t
  | .el s => .el
    { val₁ := s.val₂
      val₂ := s.val₁
      den₁ := s.den₂
      den₂ := s.den₁
      rel := fun p ρ h => valueRel_symm (s.rel p ρ h)
      ty := s.ty₂ }
  | .ty s => .ty
    { code₁ := s.code₂
      code₂ := s.code₁
      den₁ := s.den₂
      den₂ := s.den₁
      rel := fun p ρ h => ((M.C.S p).codeEq_equiv _).symm (s.rel p ρ h) }

/-- `Der.trans`. -/
def trans {e₁ e₂ e₃ t : Tm m} : Interp M Γ e₁ e₂ t → Interp M Γ e₂ e₃ t → Interp M Γ e₁ e₃ t
  | .el a, s₂ => .el
    { val₁ := a.val₁
      val₂ := fun p ρ h => ⟨_, _, s₂.el₂ p ρ h _ (a.ty p ρ h)⟩
      den₁ := a.den₁
      den₂ := fun p ρ h => s₂.den_el₂ p ρ h _ (a.ty p ρ h)
      rel := fun p ρ h => valueRel_trans (a.rel p ρ h)
        (valueRel_trans (denotes_functional (valuationRel_refl ρ) (a.den₂ p ρ h) (s₂.den_el₁ p ρ h _ (a.ty p ρ h)))
          (valueRel_iff.mpr (s₂.el_rel p ρ h _ (a.ty p ρ h))))
      ty := a.ty }
  | .ty a, s₂ => .ty
    { code₁ := a.code₁
      code₂ := s₂.code₂
      den₁ := a.den₁
      den₂ := s₂.den_code₂
      rel := fun p ρ h => ((M.C.S p).codeEq_equiv _).trans (a.rel p ρ h)
        (((M.C.S p).codeEq_equiv _).trans
          (denotesTy_functional (valuationRel_refl ρ) (a.den₂ p ρ h) (s₂.den_code₁ p ρ h)) (s₂.code_rel p ρ h)) }

/-- `Der.defeqDF`. -/
def defeqDF {l : Nat} {e₁ e₂ t₁ t₂ : Tm m} (st : Interp M Γ t₁ t₂ (.sort l)) (s : Interp M Γ e₁ e₂ t₁) :
    Interp M Γ e₁ e₂ t₂ :=
  Interp.mk (fun p ρ h => st.code₁ p ρ h)
    (fun p ρ h => s.el₁ p ρ h _ (st.den_code₁ p ρ h))
    (fun p ρ h => s.el₂ p ρ h _ (st.den_code₁ p ρ h))
    (fun p ρ h => st.den_code₁₂ p ρ h)
    (fun p ρ h => s.den_el₁ p ρ h _ _)
    (fun p ρ h => s.den_el₂ p ρ h _ _)
    (fun p ρ h => s.el_rel p ρ h _ _)

/-- `Der.proofIrrel`. -/
def proofIrrel {q h₁ h₂ : Tm m} (sp : Interp M Γ q q (.sort 0)) (s₁ : Interp M Γ h₁ h₁ q)
    (s₂ : Interp M Γ h₂ h₂ q) : Interp M Γ h₁ h₂ q :=
  Interp.mk (fun p ρ h => sp.code₁ p ρ h)
    (fun p ρ h => s₁.el₁ p ρ h _ (sp.den_code₁ p ρ h))
    (fun p ρ h => s₂.el₁ p ρ h _ (sp.den_code₁ p ρ h))
    (fun p ρ h => sp.den_code₁ p ρ h)
    (fun p ρ h => s₁.den_el₁ p ρ h _ _)
    (fun p ρ h => s₂.den_el₁ p ρ h _ _)
    (fun p _ _ => related_of_prop ((M.C.S p).codeEq_refl _) _ _)

/-- `Der.annCohQ`: terms with the same skeleton have related values. -/
def annCohQ {x y t : Tm m} (hs : x.skelQ = y.skelQ) : Interp M Γ x x t → Interp M Γ y y t → Interp M Γ x y t
  | .el a, sy => .el
    { val₁ := a.val₁
      val₂ := fun p ρ h => ⟨_, _, sy.el₁ p ρ h _ (a.ty p ρ h)⟩
      den₁ := a.den₁
      den₂ := fun p ρ h => sy.den_el₁ p ρ h _ (a.ty p ρ h)
      rel := fun p ρ h => denotes_coh hs (valuationRel_refl ρ) (a.den₁ p ρ h) (sy.den_el₁ p ρ h _ (a.ty p ρ h))
      ty := a.ty }
  | .ty a, sy => .ty
    { code₁ := a.code₁
      code₂ := sy.code₁
      den₁ := a.den₁
      den₂ := sy.den_code₁
      rel := fun p ρ h => tyRel_iff.mp
        (denotesTy_coh hs (valuationRel_refl ρ) (a.den₁ p ρ h) (sy.den_code₁ p ρ h)) }

/-- `Der.annCohSig`. -/
def annCohSig {x y t : Tm m} (hx : x.pureSig = true) (hy : y.pureSig = true) (hs : x.skelSig = y.skelSig)
    (sx : Interp M Γ x x t) (sy : Interp M Γ y y t) : Interp M Γ x y t :=
  annCohQ ((skelQ_eq_skelSig x hx).trans (hs.trans (skelQ_eq_skelSig y hy).symm)) sx sy

/-- `Der.annCoh`. -/
def annCoh {x y t : Tm m} (hx : x.pure = true) (hy : y.pure = true) (hs : x.skel = y.skel)
    (sx : Interp M Γ x x t) (sy : Interp M Γ y y t) : Interp M Γ x y t :=
  annCohSig (cohSig_of_coh hx hy hs).1 (cohSig_of_coh hx hy hs).2.1 (cohSig_of_coh hx hy hs).2.2 sx sy

/-- The valid valuations of `Γ, A₂` are valid valuations of `Γ, A₁` for equal types `A₁`, `A₂`. -/
theorem valid_ctxConv {l : Nat} {A₁ A₂ : Tm m} (sA : Interp M Γ A₁ A₂ (.sort l)) {p : K.P}
    {ρ : Valuation M.C p (m + 1)} (h : Valid M (Γ.snoc A₂) p ρ) : Valid M (Γ.snoc A₁) p ρ :=
  valid_of_tail (valid_tail h)
    (denotesTy_of_tyRel (v := ⟨l, sA.code₁ p (tailV ρ) (valid_tail h)⟩) (w := ⟨(ρ fz).1, (ρ fz).2.1⟩)
      (sA.den_code₁ p (tailV ρ) (valid_tail h))
      (denotesTy_coh rfl (valuationRel_refl _) (sA.den_code₁₂ p (tailV ρ) (valid_tail h)) (valid_head h)))

/-- `Der.ctxConv`. -/
def ctxConv {l : Nat} {A₁ A₂ : Tm m} {x y t : Tm (m + 1)} (sA : Interp M Γ A₁ A₂ (.sort l)) :
    Interp M (Γ.snoc A₁) x y t → Interp M (Γ.snoc A₂) x y t
  | .el s => .el (s.transport (fun _ ρ _ => ρ) (fun _ _ h => valid_ctxConv sA h)
      (fun _ _ _ => ⟨fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩)
      (fun _ _ _ => ⟨fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩)
      (fun _ _ _ => ⟨fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩))
  | .ty s => .ty (s.transport (fun _ ρ _ => ρ) (fun _ _ h => valid_ctxConv sA h)
      (fun _ _ _ => ⟨fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩)
      (fun _ _ _ => ⟨fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩))

/-- A weakened term denotes at a valuation what the term denotes at the tail of the valuation. -/
theorem pres_wk {A : Tm m} (e : Tm m) :
    Pres (M := M) (Δ := Γ.snoc A) (fun _ ρ _ => tailV ρ) e e.wk :=
  fun _ ρ _ =>
    ⟨fun _ _ _ => ⟨fun d => (denotes_wk e (tailV ρ) (ρ fz)).mp (denotes_resp_env (valuationRel_tail ρ) d),
        fun d => denotes_resp_env (valuationRel_symm (valuationRel_tail ρ))
          ((denotes_wk e (tailV ρ) (ρ fz)).mpr d)⟩,
      fun _ _ => ⟨fun d => (denotesTy_wk e (tailV ρ) (ρ fz)).mp (denotesTy_resp_env (valuationRel_tail ρ) d),
        fun d => denotesTy_resp_env (valuationRel_symm (valuationRel_tail ρ))
          ((denotesTy_wk e (tailV ρ) (ρ fz)).mpr d)⟩⟩

/-- `Der.wkDF`. -/
def wkDF {l : Nat} {A x y t : Tm m} (_sA : Interp M Γ A A (.sort l)) :
    Interp M Γ x y t → Interp M (Γ.snoc A) x.wk y.wk t.wk
  | .el s => .el (s.transport (fun _ ρ _ => tailV ρ) (fun _ _ h => valid_tail h) (pres_wk x) (pres_wk y)
      (pres_wk t))
  | .ty s => .ty (s.transport (fun _ ρ _ => tailV ρ) (fun _ _ h => valid_tail h) (pres_wk x) (pres_wk y))

/-- An instance denotes at a valuation what the term denotes at the valuation extended by the value. -/
theorem pres_inst {A a : Tm m} (hA : ∀ l, A = .sort l → l < n) (sa : Interp M Γ a a A) (e : Tm (m + 1)) :
    Pres (M := M) (Δ := Γ) (fun p ρ h => extendValuation ρ (sa.val hA p ρ h)) e (e.inst a) :=
  fun p ρ h => ⟨fun _ _ _ => denotes_inst e a ρ (sa.den_val hA p ρ h),
    fun _ _ => denotesTy_inst e a ρ (sa.den_val hA p ρ h)⟩

/-- `Der.instDF`. -/
def instDF {A a : Tm m} {x y t : Tm (m + 1)} (hA : ∀ l, A = .sort l → l < n) (sa : Interp M Γ a a A) :
    Interp M (Γ.snoc A) x y t → Interp M Γ (x.inst a) (y.inst a) (t.inst a)
  | .el s => .el (s.transport (fun p ρ h => extendValuation ρ (sa.val hA p ρ h))
      (fun p ρ h => valid_ext h (sa.ty_val hA p ρ h)) (pres_inst hA sa x) (pres_inst hA sa y) (pres_inst hA sa t))
  | .ty s => .ty (s.transport (fun p ρ h => extendValuation ρ (sa.val hA p ρ h))
      (fun p ρ h => valid_ext h (sa.ty_val hA p ρ h)) (pres_inst hA sa x) (pres_inst hA sa y))

/-- A `let` denotes what the instance of its body denotes, when the bound term denotes an element. -/
theorem denotes_letE {A v : Tm m} {b : Tm (m + 1)} {p : K.P} {ρ : Valuation M.C p m} {w : Value M.C p}
    {ℓ : Nat} {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T} (hv : Denotes M v p ρ w.1 w.2.1 w.2.2)
    (hb : Denotes M (b.inst v) p ρ ℓ T x) : Denotes M (.letE A v b) p ρ ℓ T x :=
  Or.inl (cl_of ⟨w, ℓ, T, x, hv, (denotes_inst b v ρ hv).mp hb, rfl⟩)

/-- `Der.zeta`. -/
def zeta {l₁ l₂ : Nat} {A v r : Tm m} {b : Tm (m + 1)} (sA : Interp M Γ A A (.sort l₁)) (sv : Interp M Γ v v A)
    (sr : Interp M Γ r r (.sort l₂)) (sb : Interp M Γ (b.inst v) (b.inst v) r) :
    Interp M Γ (.letE A v b) (b.inst v) r :=
  Interp.mk (fun p ρ h => sr.code₁ p ρ h)
    (fun p ρ h => sb.el₁ p ρ h _ (sr.den_code₁ p ρ h))
    (fun p ρ h => sb.el₁ p ρ h _ (sr.den_code₁ p ρ h))
    (fun p ρ h => sr.den_code₁ p ρ h)
    (fun p ρ h => denotes_letE (w := ⟨l₁, sA.code₁ p ρ h, sv.el₁ p ρ h _ (sA.den_code₁ p ρ h)⟩)
      (sv.den_el₁ p ρ h _ (sA.den_code₁ p ρ h)) (sb.den_el₁ p ρ h _ _))
    (fun p ρ h => sb.den_el₁ p ρ h _ _)
    (fun _ _ _ => Related.refl _)

/-- The valuation of the values of a substitution. -/
abbrev substV {m' : Nat} {Δ : Ctx m'} (σ : Fin m → Tm m')
    (hσ : ∀ i l, (Γ.get i).subst σ = .sort l → l < n) (sσ : ∀ i, Interp M Δ (σ i) (σ i) ((Γ.get i).subst σ))
    (p : K.P) (ρ : Valuation M.C p m') (h : Valid M Δ p ρ) : Valuation M.C p m :=
  fun i => (sσ i).val (hσ i) p ρ h

theorem substDenotes_substV {m' : Nat} {Δ : Ctx m'} (σ : Fin m → Tm m')
    (hσ : ∀ i l, (Γ.get i).subst σ = .sort l → l < n) (sσ : ∀ i, Interp M Δ (σ i) (σ i) ((Γ.get i).subst σ))
    (p : K.P) (ρ : Valuation M.C p m') (h : Valid M Δ p ρ) : SubstDenotes σ ρ (substV σ hσ sσ p ρ h) :=
  fun i => (sσ i).den_val (hσ i) p ρ h

theorem valid_substV {m' : Nat} {Δ : Ctx m'} (σ : Fin m → Tm m')
    (hσ : ∀ i l, (Γ.get i).subst σ = .sort l → l < n) (sσ : ∀ i, Interp M Δ (σ i) (σ i) ((Γ.get i).subst σ))
    (p : K.P) (ρ : Valuation M.C p m') (h : Valid M Δ p ρ) : Valid M Γ p (substV σ hσ sσ p ρ h) :=
  fun i => (denotesTy_subst (substDenotes_substV σ hσ sσ p ρ h)).mp ((sσ i).ty_val (hσ i) p ρ h)

theorem pres_subst {m' : Nat} {Δ : Ctx m'} (σ : Fin m → Tm m')
    (hσ : ∀ i l, (Γ.get i).subst σ = .sort l → l < n) (sσ : ∀ i, Interp M Δ (σ i) (σ i) ((Γ.get i).subst σ))
    (e : Tm m) : Pres (substV σ hσ sσ) e (e.subst σ) :=
  fun p ρ h => ⟨fun _ _ _ => denotes_subst (substDenotes_substV σ hσ sσ p ρ h),
    fun _ _ => denotesTy_subst (substDenotes_substV σ hσ sσ p ρ h)⟩

/-- `Der.substDF`. -/
def substDF {m' : Nat} {Δ : Ctx m'} (σ : Fin m → Tm m') {x y t : Tm m}
    (hσ : ∀ i l, (Γ.get i).subst σ = .sort l → l < n) (sσ : ∀ i, Interp M Δ (σ i) (σ i) ((Γ.get i).subst σ)) :
    Interp M Γ x y t → Interp M Δ (x.subst σ) (y.subst σ) (t.subst σ)
  | .el s => .el (s.transport (substV σ hσ sσ) (valid_substV σ hσ sσ) (pres_subst σ hσ sσ x)
      (pres_subst σ hσ sσ y) (pres_subst σ hσ sσ t))
  | .ty s => .ty (s.transport (substV σ hσ sσ) (valid_substV σ hσ sσ) (pres_subst σ hσ sσ x)
      (pres_subst σ hσ sσ y))

end Full

end SheafModel
