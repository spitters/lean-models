/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.DenotationLemmas

/-!
# Terms that differ in their annotations have equal values

The terms carry the types of the domains and codomains of their functions. Two terms with the same skeleton have related
values.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}}

section Den

variable {n : Nat} {M : FragmentModel.{v, w} Goal K n}

/-- **Coherence with `Σ`**: two terms of
`Tm.pureSig` with the same `Tm.skelSig` denote related values at related valuations. -/
theorem denotes_cohSig {m : Nat} (x : Tm m) (hx : x.pureSig = true) : ∀ (y : Tm m), y.pureSig = true →
    x.skelSig = y.skelSig → ∀ {p : K.P} {ρ ρ' : Valuation M p m} (_ : ValuationRel ρ ρ') {ℓ ℓ' : Nat}
    {T : (M.C.S p).U ℓ} {T' : (M.C.S p).U ℓ'} {v : (M.C.S p).El T} {v' : (M.C.S p).El T'},
    Denotes M x p ρ ℓ T v → Denotes M y p ρ' ℓ' T' v' → ValueRel M ⟨ℓ, T, v⟩ ⟨ℓ', T', v'⟩ := by
  induction x with
  | var i =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i j
    injection hs with _ e
    subst e
    exact valueRel_trans (valueRel_symm h) (valueRel_trans (hρ i) h')
  | sort l =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l'
    injection hs with _ e
    subst e
    obtain ⟨_, _, hv⟩ := h
    obtain ⟨_, _, hv'⟩ := h'
    exact valueRel_trans (valueRel_symm hv) hv'
  | pi l₁ l₂ A B ihA ihB =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₁' l₂' A' B'
    injection hs with _ e₁ e₂ sA sB
    subst e₁ e₂
    have hx' : (A.pureSig && B.pureSig) = true := hx
    have hy' : (A'.pureSig && B'.pureSig) = true := hy
    obtain ⟨hb₁, hb₂, A₀, B₀, hA, hB, h0, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', hA', hB', h0', hv'⟩ := h'
    obtain ⟨_, a, kA, cA⟩ := hA
    obtain ⟨_, a', kA', cA'⟩ := hA'
    have c₀ := codeEq_of_univ (ihA (band_left hx') A' (band_left hy') sA hρ kA kA') cA cA'
    have cP : (M.C.S p).CodeEq (piFamily M l₂ hb₁ hb₂ A₀ B₀) (piFamily M l₂ hb₁ hb₂ A₀' B₀') :=
      piFamily_congr hb₁ hb₂ c₀
      fun hq y y' r => by
        obtain ⟨_, b, kB, cB⟩ := hB _ hq y
        obtain ⟨_, b', kB', cB'⟩ := hB' _ hq y'
        exact codeEq_of_univ
          (ihB (band_right hx') B' (band_right hy') sB (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) kB kB') cB cB'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_univIn h0 h0' cP) hv')
  | lam l₁ l₂ A B b ihA _ ihb =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₁' l₂' A' B' b'
    injection hs with _ e₁ e₂ sA _ sb
    subst e₁ e₂
    have hx' : ((A.pureSig && B.pureSig) && b.pureSig) = true := hx
    have hy' : ((A'.pureSig && B'.pureSig) && b'.pureSig) = true := hy
    obtain ⟨_, _, A₀, B₀, f, hA, _, hb, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', f', hA', _, hb', hv'⟩ := h'
    obtain ⟨_, a, kA, cA⟩ := hA
    obtain ⟨_, a', kA', cA'⟩ := hA'
    have c₀ := codeEq_of_univ (ihA (band_left (band_left hx')) A' (band_left (band_left hy')) sA hρ kA kA') cA cA'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr (lamFamily_related _ _ f f' c₀
      (fun hq y y' r => (valueRel_iff.mp (ihb (band_right hx') b' (band_right hy') sb
        (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) (hb _ hq y) (hb' _ hq y'))).codeEq)
      (fun hq y y' r => valueRel_iff.mp (ihb (band_right hx') b' (band_right hy') sb
        (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) (hb _ hq y) (hb' _ hq y'))))) hv')
  | app l₁ l₂ A B f a _ _ ihf iha =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases l₂
    case succ => exact (h : False).elim
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₁' l₂' A' B' f' a'
    injection hs with _ e₁ e₂ _ _ sf sa
    subst e₁ e₂
    have hx' : ((((A.pureSig && B.pureSig) && f.pureSig) && a.pureSig)) = true := hx
    have hy' : ((((A'.pureSig && B'.pureSig) && f'.pureSig) && a'.pureSig)) = true := hy
    obtain ⟨_, _, A₀, B₀, F, y, _, _, fragment, ka, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', F', y', _, _, kf', ka', hv'⟩ := h'
    have rF := valueRel_iff.mp (ihf (band_right (band_left hx')) f' (band_right (band_left hy')) sf hρ
      fragment kf')
    have ry : Related (M.C.S p) (atRefl M y) (atRefl M y') :=
      Related.trans (Related.symm (Related.cast _ _)) (Related.trans (valueRel_iff.mp (iha (band_right hx') a'
        (band_right hy') sa hρ ka ka')) (Related.cast _ _))
    have cB : (M.C.S p).CodeEq (B₀.fam (K.refl p) (atRefl M y))
        (B₀'.fam (K.refl p) (atRefl M y')) :=
      M.prop_ext (fun hq _ => M.C.resEl hq (M.app F' (K.refl p) (atRefl M y')))
        (fun hq _ => M.C.resEl hq (M.app F (K.refl p) (atRefl M y)))
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr ⟨cB, M.C.prop_irrel _ _⟩) hv')
  | letE A v b _ ihv ihb =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i A' v' b'
    injection hs with _ _ sv sb
    have hx' : ((A.pureSig && v.pureSig) && b.pureSig) = true := hx
    have hy' : ((A'.pureSig && v'.pureSig) && b'.pureSig) = true := hy
    obtain ⟨w, hw, hb⟩ := h
    obtain ⟨w', hw', hb'⟩ := h'
    exact ihb (band_right hx') b' (band_right hy') sb
      (valuationRel_extendValuation hρ (ihv (band_right (band_left hx')) v' (band_right (band_left hy')) sv hρ hw hw'))
      hb hb'
  | nat =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    obtain ⟨_, hv⟩ := h
    obtain ⟨_, hv'⟩ := h'
    exact valueRel_trans (valueRel_symm hv) hv'
  | zero =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    exact valueRel_trans (valueRel_symm h) h'
  | succ e ih =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i e'
    injection hs with _ se
    obtain ⟨x₀, he, hv⟩ := h
    obtain ⟨x₀', he', hv'⟩ := h'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr (Related.of_eqv
      (M.localSucc_resp (Related.eqv (valueRel_iff.mp (ih hx e' hy se hρ he he')))))) hv')
  | natRec l C z s e ihC ihz ihs ihe =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l' C' z' s' e'
    injection hs with _ el sC sz ss se
    subst el
    have hx' : (((C.pureSig && z.pureSig) && s.pureSig) && e.pureSig) = true := hx
    have hy' : (((C'.pureSig && z'.pureSig) && s'.pureSig) && e'.pureSig) = true := hy
    obtain ⟨A₀, cN, C₀, z₀, s₀, x₀, v, hC, hz, hs, he, hl, hv⟩ := h
    obtain ⟨A₀', cN', C₀', z₀', s₀', x₀', v', hC', hz', hs', he', hl', hv'⟩ := h'
    have ex : Related (M.C.S p) x₀ x₀' :=
      valueRel_iff.mp (ihe (band_right hx') e' (band_right hy') se hρ he he')
    have rn : ∀ {q : K.P} (hq : K.le q p) (j : Nat),
        Related (M.C.S q) (numAt M cN hq j) (numAt M cN' hq j) := fun _ j => related_numIn_numIn _ _ j
    have hrec : ∀ {q : K.P} (hq : K.le q p) (j : Nat), Related (M.C.S q)
        (Nat.rec (motive := fun k => (M.C.S q).El (C₀.fam hq (numAt M cN hq k)))
          (z₀ hq) (s₀ hq) j)
        (Nat.rec (motive := fun k => (M.C.S q).El (C₀'.fam hq (numAt M cN' hq k)))
          (z₀' hq) (s₀' hq) j) := by
      intro q hq j
      induction j with
      | zero =>
        exact valueRel_iff.mp (ihz (band_right (band_left (band_left hx'))) z'
          (band_right (band_left (band_left hy'))) sz (valuationRel_restrictValuation hq hρ) (hz q hq) (hz' q hq))
      | succ j ih =>
        exact valueRel_iff.mp (ihs (band_right (band_left hx')) s' (band_right (band_left hy')) ss
          (valuationRel_extendValuation (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr (rn hq j)))
          (valueRel_iff.mpr ih)) (hs q hq j _) (hs' q hq j _))
    have cC : (M.C.S p).CodeEq (C₀.at ((M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm cN) x₀))
        (C₀'.at ((M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm cN') x₀')) := by
      obtain ⟨_, a, ka, ca⟩ := hC p (K.refl p) (SheafModel.atR M.C
        ((M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm cN) x₀))
      obtain ⟨_, a', ka', ca'⟩ := hC' p (K.refl p) (SheafModel.atR M.C
        ((M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm cN') x₀'))
      exact codeEq_of_univ (ihC (band_left (band_left (band_left hx'))) C'
        (band_left (band_left (band_left hy'))) sC (valuationRel_extendValuation (valuationRel_restrictValuation _ hρ) (valueRel_iff.mpr
        (Related.trans (Related.symm (Related.cast _ _)) (Related.trans (Related.symm (Related.cast _ _)) (Related.trans ex
          (Related.trans (Related.cast _ _) (Related.cast _ _))))))) ka ka') ca ca'
    have hvv : Related (M.C.S p) v v' := by
      refine Related.trans (Related.cast cC v) (Related.of_eqv (M.separated _ (M.cov.dense (M.natCase x₀).cov) _ _ ?_))
      intro q hq hm
      refine hm.elim fun m => ?_
      have sk := (M.natCase x₀).num_spec q hq m
      have sk' : Related (M.C.S q) (M.C.resEl hq x₀') (M.nat.natIn ((M.natCase x₀).num q hq m)) :=
        Related.trans (M.C.resEl_related hq (Related.symm ex)) sk
      exact Related.eqv (Related.trans (M.C.resEl_related hq (Related.symm (Related.cast cC v))) (Related.trans (hl q hq _ sk)
        (Related.trans (hrec hq _) (Related.symm (hl' q hq _ sk')))))
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr hvv) hv')
  | eq l A a b _ iha ihb =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₀ A' a' b'
    injection hs with _ el _ sa sb
    subst el
    have hx' : ((A.pureSig && a.pureSig) && b.pureSig) = true := hx
    have hy' : ((A'.pureSig && a'.pureSig) && b'.pureSig) = true := hy
    obtain ⟨h0, A₀, x₀, y₀, _, ha, hb, hv⟩ := h
    obtain ⟨h0', A₀', x₀', y₀', _, ha', hb', hv'⟩ := h'
    have rx := valueRel_iff.mp (iha (band_right (band_left hx')) a' (band_right (band_left hy')) sa
      hρ ha ha')
    have ry := valueRel_iff.mp (ihb (band_right hx') b' (band_right hy') sb hρ hb hb')
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_univIn h0 h0' (M.eq_congr rx ry)) hv')
  | refl l A a _ iha =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₀ A' a'
    injection hs with _ el _ sa
    subst el
    have hx' : (A.pureSig && a.pureSig) = true := hx
    have hy' : (A'.pureSig && a'.pureSig) = true := hy
    obtain ⟨A₀, x₀, _, ha, hv⟩ := h
    obtain ⟨A₀', x₀', _, ha', hv'⟩ := h'
    have rx := valueRel_iff.mp (iha (band_right hx') a' (band_right hy') sa hρ ha ha')
    exact valueRel_trans (valueRel_symm hv)
      (valueRel_trans (valueRel_iff.mpr ⟨M.eq_congr rx rx, M.C.prop_irrel _ _⟩) hv')
  | eqRec l₁ l A a C rr b pf _ _ _ ihr _ _ =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₀ l₀' A' a' C' rr' b' pf'
    injection hs with _ el el' _ _ _ sr _ _
    subst el el'
    have hx' : (((C.pureSig && rr.pureSig) && b.pureSig) && pf.pureSig) = true := hx
    have hy' : (((C'.pureSig && rr'.pureSig) && b'.pureSig) && pf'.pureSig) = true := hy
    obtain ⟨A₀, x₀, y₀, C₀, r₀, pv, cC, _, _, _, related, _, _, hv⟩ := h
    obtain ⟨A₀', x₀', y₀', C₀', r₀', pv', cC', _, _, _, hr', _, _, hv'⟩ := h'
    have rr0 := valueRel_iff.mp (ihr (band_right (band_left (band_left hx'))) rr'
      (band_right (band_left (band_left hy'))) sr hρ related hr')
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr (Related.trans (Related.symm (Related.cast _ _))
      (Related.trans rr0 (Related.cast _ _)))) hv')
  | sum l A B ihA ihB =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₀ A' B'
    injection hs with _ el sA sB
    subst el
    have hx' : (A.pureSig && B.pureSig) = true := hx
    have hy' : (A'.pureSig && B'.pureSig) = true := hy
    obtain ⟨_, _, h₁, A₀, B₀, ⟨_, a, kA, cA⟩, ⟨_, b, kB, cB⟩, hv⟩ := h
    obtain ⟨_, _, _, A₀', B₀', ⟨_, a', kA', cA'⟩, ⟨_, b', kB', cB'⟩, hv'⟩ := h'
    have c₁ := codeEq_of_univ (ihA (band_left hx') A' (band_left hy') sA hρ kA kA') cA cA'
    have c₂ := codeEq_of_univ (ihB (band_right hx') B' (band_right hy') sB hρ kB kB') cB cB'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_univIn h₁ _ (M.sumCode_congr _ _ c₁ c₂)) hv')
  | inl l A B a ihA ihB iha =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₀ A' B' a'
    injection hs with _ el sA sB sa
    subst el
    have hx' : ((A.pureSig && B.pureSig) && a.pureSig) = true := hx
    have hy' : ((A'.pureSig && B'.pureSig) && a'.pureSig) = true := hy
    obtain ⟨_, _, A₀, B₀, y, ⟨_, a₁, kA, cA⟩, ⟨_, b₁, kB, cB⟩, ky, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', y', ⟨_, a₁', kA', cA'⟩, ⟨_, b₁', kB', cB'⟩, ky', hv'⟩ := h'
    have c₁ := codeEq_of_univ (ihA (band_left (band_left hx')) A' (band_left (band_left hy')) sA
      hρ kA kA') cA cA'
    have c₂ := codeEq_of_univ (ihB (band_right (band_left hx')) B' (band_right (band_left hy'))
      sB hρ kB kB') cB cB'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr
      (inl_related c₁ c₂ (valueRel_iff.mp (iha (band_right hx') a' (band_right hy') sa hρ ky ky'))))
      hv')
  | inr l A B b ihA ihB iha =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₀ A' B' b'
    injection hs with _ el sA sB sb
    subst el
    have hx' : ((A.pureSig && B.pureSig) && b.pureSig) = true := hx
    have hy' : ((A'.pureSig && B'.pureSig) && b'.pureSig) = true := hy
    obtain ⟨_, _, A₀, B₀, y, ⟨_, a₁, kA, cA⟩, ⟨_, b₁, kB, cB⟩, ky, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', y', ⟨_, a₁', kA', cA'⟩, ⟨_, b₁', kB', cB'⟩, ky', hv'⟩ := h'
    have c₁ := codeEq_of_univ (ihA (band_left (band_left hx')) A' (band_left (band_left hy')) sA
      hρ kA kA') cA cA'
    have c₂ := codeEq_of_univ (ihB (band_right (band_left hx')) B' (band_right (band_left hy'))
      sB hρ kB kB') cB cB'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr
      (inr_related c₁ c₂ (valueRel_iff.mp (iha (band_right hx') b' (band_right hy') sb hρ ky ky'))))
      hv')
  | sumRec l l' A B C c₁ c₂ e ihA ihB ihC ihc₁ ihc₂ ihe =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₀ l₀' A' B' C' c₁' c₂' e'
    injection hs with _ el el' sA sB sC sc₁ sc₂ se
    subst el el'
    have hx' : (((((A.pureSig && B.pureSig) && C.pureSig) && c₁.pureSig) && c₂.pureSig) && e.pureSig) = true := hx
    have hy' : (((((A'.pureSig && B'.pureSig) && C'.pureSig) && c₁'.pureSig) && c₂'.pureSig) && e'.pureSig) = true :=
      hy
    obtain ⟨h₀, hl, A₀, B₀, S₀, cS, C₀, s, ⟨_, a, kA, cA⟩, ⟨_, b, kB, cB⟩, hC, ke, v, k₁, k₂, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', S₀', cS', C₀', s', ⟨_, a', kA', cA'⟩, ⟨_, b', kB', cB'⟩, hC', ke', v', k₁',
      k₂', hv'⟩ := h'
    have cc₁ := codeEq_of_univ (ihA (band_left (band_left (band_left (band_left (band_left hx'))))) A'
      (band_left (band_left (band_left (band_left (band_left hy'))))) sA hρ kA kA') cA cA'
    have cc₂ := codeEq_of_univ (ihB (band_right (band_left (band_left (band_left (band_left hx')))))
      B' (band_right (band_left (band_left (band_left (band_left hy'))))) sB hρ kB kB') cB cB'
    have es : Related (M.C.S p) s s' :=
      valueRel_iff.mp (ihe (band_right hx') e' (band_right hy') se hρ ke ke')
    have cC : (M.C.S p).CodeEq (C₀.at s) (C₀'.at s') := by
      obtain ⟨_, c, kc, cc⟩ := hC p (K.refl p) (SheafModel.atR M.C s)
      obtain ⟨_, c', kc', cc'⟩ := hC' p (K.refl p) (SheafModel.atR M.C s')
      exact codeEq_of_univ (ihC (band_right (band_left (band_left (band_left hx')))) C'
        (band_right (band_left (band_left (band_left hy')))) sC (valuationRel_extendValuation (valuationRel_restrictValuation _ hρ)
        (valueRel_iff.mpr (Related.trans (Related.symm (Related.cast _ _)) (Related.trans es (Related.cast _ _))))) kc kc') cc cc'
    have hvv : Related (M.C.S p) v v' := by
      refine Related.trans (Related.cast cC v) (Related.of_eqv (M.separated _
        (M.cov.dense (M.sumCase (h₁ := h₀) (h := hl) ((M.C.S p).cast cS s)).1) _ _ ?_))
      intro q hq hm
      refine hm.elim fun m => ?_
      have r0 : Related (M.C.S q) (M.C.resEl hq s) (M.C.resEl hq ((M.C.S p).cast cS s)) :=
        M.C.resEl_related hq (Related.cast cS s)
      have r0' : Related (M.C.S q) (M.C.resEl hq s') (M.C.resEl hq ((M.C.S p).cast cS s)) :=
        Related.trans (M.C.resEl_related hq (Related.symm es)) r0
      rcases ((M.sumCase (h₁ := h₀) (h := hl) ((M.C.S p).cast cS s)).2 q hq m) with ⟨y, ey⟩ | ⟨y, ey⟩
      · have ry : Related (M.C.S q) y ((M.C.S q).cast (M.C.resU_congr hq cc₁) y) := Related.cast _ y
        have e₁ : Related (M.C.S q) (M.C.resEl hq s')
            (M.inlEl (h₁ := h₀) (h := hl) (B := M.C.resU hq B₀') ((M.C.S q).cast (M.C.resU_congr hq cc₁) y)) :=
          Related.trans r0' (Related.trans ey (M.inlEl_related h₀ hl (M.C.resU_congr hq cc₂) _ _ ry))
        have k := ihc₁ (band_right (band_left (band_left hx'))) c₁'
          (band_right (band_left (band_left hy'))) sc₁ (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr ry))
          (k₁ q hq y (Related.trans r0 ey)) (k₁' q hq _ e₁)
        exact Related.eqv (Related.trans (M.C.resEl_related hq (Related.symm (Related.cast cC v))) (valueRel_iff.mp k))
      · have ry : Related (M.C.S q) y ((M.C.S q).cast (M.C.resU_congr hq cc₂) y) := Related.cast _ y
        have e₂ : Related (M.C.S q) (M.C.resEl hq s')
            (M.inrEl (h₁ := h₀) (h := hl) (A := M.C.resU hq A₀') ((M.C.S q).cast (M.C.resU_congr hq cc₂) y)) :=
          Related.trans r0' (Related.trans ey (M.inrEl_related h₀ hl (M.C.resU_congr hq cc₁) _ _ ry))
        have k := ihc₂ (band_right (band_left hx')) c₂' (band_right (band_left hy')) sc₂
          (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr ry)) (k₂ q hq y (Related.trans r0 ey)) (k₂' q hq _ e₂)
        exact Related.eqv (Related.trans (M.C.resEl_related hq (Related.symm (Related.cast cC v))) (valueRel_iff.mp k))
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr hvv) hv')
  | unit l =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    injection hs with _ el
    subst el
    obtain ⟨_, _, _, hv⟩ := h
    obtain ⟨_, _, _, hv'⟩ := h'
    exact valueRel_trans (valueRel_symm hv) hv'
  | star l =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    injection hs with _ el
    subst el
    obtain ⟨_, _, hv⟩ := h
    obtain ⟨_, _, hv'⟩ := h'
    exact valueRel_trans (valueRel_symm hv) hv'
  | sig l₁ l₂ A B ihA ihB =>
    fragment_absurd
  | pair l₁ l₂ A B a b ihA ihB iha ihb =>
    fragment_absurd
  | fst l₁ l₂ A B e ihA ihB ihe =>
    fragment_absurd
  | snd l₁ l₂ A B e ihA ihB ihe =>
    fragment_absurd
  | _ => intro y hy; exact absurd hx Bool.false_ne_true

/-- **Coherence with `Σ` and quotients**: two terms of
`Tm.pureQ` with the same `Tm.skelQ` denote related values at related valuations. -/
theorem denotes_cohQ {m : Nat} (x : Tm m) (hx : x.pureQ = true) : ∀ (y : Tm m), y.pureQ = true →
    x.skelQ = y.skelQ → ∀ {p : K.P} {ρ ρ' : Valuation M p m} (_ : ValuationRel ρ ρ') {ℓ ℓ' : Nat}
    {T : (M.C.S p).U ℓ} {T' : (M.C.S p).U ℓ'} {v : (M.C.S p).El T} {v' : (M.C.S p).El T'},
    Denotes M x p ρ ℓ T v → Denotes M y p ρ' ℓ' T' v' → ValueRel M ⟨ℓ, T, v⟩ ⟨ℓ', T', v'⟩ := by
  induction x with
  | var i =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i j
    injection hs with _ e
    subst e
    exact valueRel_trans (valueRel_symm h) (valueRel_trans (hρ i) h')
  | sort l =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l'
    injection hs with _ e
    subst e
    obtain ⟨_, _, hv⟩ := h
    obtain ⟨_, _, hv'⟩ := h'
    exact valueRel_trans (valueRel_symm hv) hv'
  | pi l₁ l₂ A B ihA ihB =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l₁' l₂' A' B'
    injection hs with _ e₁ e₂ sA sB
    subst e₁ e₂
    have hx' : (A.pureQ && B.pureQ) = true := hx
    have hy' : (A'.pureQ && B'.pureQ) = true := hy
    obtain ⟨hb₁, hb₂, A₀, B₀, hA, hB, h0, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', hA', hB', h0', hv'⟩ := h'
    obtain ⟨_, a, kA, cA⟩ := hA
    obtain ⟨_, a', kA', cA'⟩ := hA'
    have c₀ := codeEq_of_univ (ihA (band_left hx') A' (band_left hy') sA hρ kA kA') cA cA'
    have cP : (M.C.S p).CodeEq (piFamily M l₂ hb₁ hb₂ A₀ B₀) (piFamily M l₂ hb₁ hb₂ A₀' B₀') :=
      piFamily_congr hb₁ hb₂ c₀
      fun hq y y' r => by
        obtain ⟨_, b, kB, cB⟩ := hB _ hq y
        obtain ⟨_, b', kB', cB'⟩ := hB' _ hq y'
        exact codeEq_of_univ
          (ihB (band_right hx') B' (band_right hy') sB (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) kB kB') cB cB'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_univIn h0 h0' cP) hv')
  | lam l₁ l₂ A B b ihA _ ihb =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l₁' l₂' A' B' b'
    injection hs with _ e₁ e₂ sA _ sb
    subst e₁ e₂
    have hx' : ((A.pureQ && B.pureQ) && b.pureQ) = true := hx
    have hy' : ((A'.pureQ && B'.pureQ) && b'.pureQ) = true := hy
    obtain ⟨_, _, A₀, B₀, f, hA, _, hb, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', f', hA', _, hb', hv'⟩ := h'
    obtain ⟨_, a, kA, cA⟩ := hA
    obtain ⟨_, a', kA', cA'⟩ := hA'
    have c₀ := codeEq_of_univ (ihA (band_left (band_left hx')) A' (band_left (band_left hy')) sA hρ kA kA') cA cA'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr (lamFamily_related _ _ f f' c₀
      (fun hq y y' r => (valueRel_iff.mp (ihb (band_right hx') b' (band_right hy') sb
        (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) (hb _ hq y) (hb' _ hq y'))).codeEq)
      (fun hq y y' r => valueRel_iff.mp (ihb (band_right hx') b' (band_right hy') sb
        (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) (hb _ hq y) (hb' _ hq y'))))) hv')
  | app l₁ l₂ A B f a _ _ ihf iha =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases l₂
    case succ => exact (h : False).elim
    cases y
    all_goals try (injection hs; done)
    rename_i l₁' l₂' A' B' f' a'
    injection hs with _ e₁ e₂ _ _ sf sa
    subst e₁ e₂
    have hx' : ((((A.pureQ && B.pureQ) && f.pureQ) && a.pureQ)) = true := hx
    have hy' : ((((A'.pureQ && B'.pureQ) && f'.pureQ) && a'.pureQ)) = true := hy
    obtain ⟨_, _, A₀, B₀, F, y, _, _, fragment, ka, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', F', y', _, _, kf', ka', hv'⟩ := h'
    have rF := valueRel_iff.mp (ihf (band_right (band_left hx')) f' (band_right (band_left hy')) sf hρ
      fragment kf')
    have ry : Related (M.C.S p) (atRefl M y) (atRefl M y') :=
      Related.trans (Related.symm (Related.cast _ _)) (Related.trans (valueRel_iff.mp (iha (band_right hx') a'
        (band_right hy') sa hρ ka ka')) (Related.cast _ _))
    have cB : (M.C.S p).CodeEq (B₀.fam (K.refl p) (atRefl M y))
        (B₀'.fam (K.refl p) (atRefl M y')) :=
      M.prop_ext (fun hq _ => M.C.resEl hq (M.app F' (K.refl p) (atRefl M y')))
        (fun hq _ => M.C.resEl hq (M.app F (K.refl p) (atRefl M y)))
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr ⟨cB, M.C.prop_irrel _ _⟩) hv')
  | letE A v b _ ihv ihb =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i A' v' b'
    injection hs with _ _ sv sb
    have hx' : ((A.pureQ && v.pureQ) && b.pureQ) = true := hx
    have hy' : ((A'.pureQ && v'.pureQ) && b'.pureQ) = true := hy
    obtain ⟨w, hw, hb⟩ := h
    obtain ⟨w', hw', hb'⟩ := h'
    exact ihb (band_right hx') b' (band_right hy') sb
      (valuationRel_extendValuation hρ (ihv (band_right (band_left hx')) v' (band_right (band_left hy')) sv hρ hw hw'))
      hb hb'
  | nat =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try (injection hs; done)
    obtain ⟨_, hv⟩ := h
    obtain ⟨_, hv'⟩ := h'
    exact valueRel_trans (valueRel_symm hv) hv'
  | zero =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try (injection hs; done)
    exact valueRel_trans (valueRel_symm h) h'
  | succ e ih =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i e'
    injection hs with _ se
    obtain ⟨x₀, he, hv⟩ := h
    obtain ⟨x₀', he', hv'⟩ := h'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr (Related.of_eqv
      (M.localSucc_resp (Related.eqv (valueRel_iff.mp (ih hx e' hy se hρ he he')))))) hv')
  | natRec l C z s e ihC ihz ihs ihe =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l' C' z' s' e'
    injection hs with _ el sC sz ss se
    subst el
    have hx' : (((C.pureQ && z.pureQ) && s.pureQ) && e.pureQ) = true := hx
    have hy' : (((C'.pureQ && z'.pureQ) && s'.pureQ) && e'.pureQ) = true := hy
    obtain ⟨A₀, cN, C₀, z₀, s₀, x₀, v, hC, hz, hs, he, hl, hv⟩ := h
    obtain ⟨A₀', cN', C₀', z₀', s₀', x₀', v', hC', hz', hs', he', hl', hv'⟩ := h'
    have ex : Related (M.C.S p) x₀ x₀' :=
      valueRel_iff.mp (ihe (band_right hx') e' (band_right hy') se hρ he he')
    have rn : ∀ {q : K.P} (hq : K.le q p) (j : Nat),
        Related (M.C.S q) (numAt M cN hq j) (numAt M cN' hq j) := fun _ j => related_numIn_numIn _ _ j
    have hrec : ∀ {q : K.P} (hq : K.le q p) (j : Nat), Related (M.C.S q)
        (Nat.rec (motive := fun k => (M.C.S q).El (C₀.fam hq (numAt M cN hq k)))
          (z₀ hq) (s₀ hq) j)
        (Nat.rec (motive := fun k => (M.C.S q).El (C₀'.fam hq (numAt M cN' hq k)))
          (z₀' hq) (s₀' hq) j) := by
      intro q hq j
      induction j with
      | zero =>
        exact valueRel_iff.mp (ihz (band_right (band_left (band_left hx'))) z'
          (band_right (band_left (band_left hy'))) sz (valuationRel_restrictValuation hq hρ) (hz q hq) (hz' q hq))
      | succ j ih =>
        exact valueRel_iff.mp (ihs (band_right (band_left hx')) s' (band_right (band_left hy')) ss
          (valuationRel_extendValuation (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr (rn hq j)))
          (valueRel_iff.mpr ih)) (hs q hq j _) (hs' q hq j _))
    have cC : (M.C.S p).CodeEq (C₀.at ((M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm cN) x₀))
        (C₀'.at ((M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm cN') x₀')) := by
      obtain ⟨_, a, ka, ca⟩ := hC p (K.refl p) (SheafModel.atR M.C
        ((M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm cN) x₀))
      obtain ⟨_, a', ka', ca'⟩ := hC' p (K.refl p) (SheafModel.atR M.C
        ((M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm cN') x₀'))
      exact codeEq_of_univ (ihC (band_left (band_left (band_left hx'))) C'
        (band_left (band_left (band_left hy'))) sC (valuationRel_extendValuation (valuationRel_restrictValuation _ hρ) (valueRel_iff.mpr
        (Related.trans (Related.symm (Related.cast _ _)) (Related.trans (Related.symm (Related.cast _ _)) (Related.trans ex
          (Related.trans (Related.cast _ _) (Related.cast _ _))))))) ka ka') ca ca'
    have hvv : Related (M.C.S p) v v' := by
      refine Related.trans (Related.cast cC v) (Related.of_eqv (M.separated _ (M.cov.dense (M.natCase x₀).cov) _ _ ?_))
      intro q hq hm
      refine hm.elim fun m => ?_
      have sk := (M.natCase x₀).num_spec q hq m
      have sk' : Related (M.C.S q) (M.C.resEl hq x₀') (M.nat.natIn ((M.natCase x₀).num q hq m)) :=
        Related.trans (M.C.resEl_related hq (Related.symm ex)) sk
      exact Related.eqv (Related.trans (M.C.resEl_related hq (Related.symm (Related.cast cC v))) (Related.trans (hl q hq _ sk)
        (Related.trans (hrec hq _) (Related.symm (hl' q hq _ sk')))))
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr hvv) hv')
  | eq l A a b _ iha ihb =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l₀ A' a' b'
    injection hs with _ el _ sa sb
    subst el
    have hx' : ((A.pureQ && a.pureQ) && b.pureQ) = true := hx
    have hy' : ((A'.pureQ && a'.pureQ) && b'.pureQ) = true := hy
    obtain ⟨h0, A₀, x₀, y₀, _, ha, hb, hv⟩ := h
    obtain ⟨h0', A₀', x₀', y₀', _, ha', hb', hv'⟩ := h'
    have rx := valueRel_iff.mp (iha (band_right (band_left hx')) a' (band_right (band_left hy')) sa
      hρ ha ha')
    have ry := valueRel_iff.mp (ihb (band_right hx') b' (band_right hy') sb hρ hb hb')
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_univIn h0 h0' (M.eq_congr rx ry)) hv')
  | refl l A a _ iha =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l₀ A' a'
    injection hs with _ el _ sa
    subst el
    have hx' : (A.pureQ && a.pureQ) = true := hx
    have hy' : (A'.pureQ && a'.pureQ) = true := hy
    obtain ⟨A₀, x₀, _, ha, hv⟩ := h
    obtain ⟨A₀', x₀', _, ha', hv'⟩ := h'
    have rx := valueRel_iff.mp (iha (band_right hx') a' (band_right hy') sa hρ ha ha')
    exact valueRel_trans (valueRel_symm hv)
      (valueRel_trans (valueRel_iff.mpr ⟨M.eq_congr rx rx, M.C.prop_irrel _ _⟩) hv')
  | eqRec l₁ l A a C rr b pf _ _ _ ihr _ _ =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l₀ l₀' A' a' C' rr' b' pf'
    injection hs with _ el el' _ _ _ sr _ _
    subst el el'
    have hx' : (((C.pureQ && rr.pureQ) && b.pureQ) && pf.pureQ) = true := hx
    have hy' : (((C'.pureQ && rr'.pureQ) && b'.pureQ) && pf'.pureQ) = true := hy
    obtain ⟨A₀, x₀, y₀, C₀, r₀, pv, cC, _, _, _, related, _, _, hv⟩ := h
    obtain ⟨A₀', x₀', y₀', C₀', r₀', pv', cC', _, _, _, hr', _, _, hv'⟩ := h'
    have rr0 := valueRel_iff.mp (ihr (band_right (band_left (band_left hx'))) rr'
      (band_right (band_left (band_left hy'))) sr hρ related hr')
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr (Related.trans (Related.symm (Related.cast _ _))
      (Related.trans rr0 (Related.cast _ _)))) hv')
  | sum l A B ihA ihB =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l₀ A' B'
    injection hs with _ el sA sB
    subst el
    have hx' : (A.pureQ && B.pureQ) = true := hx
    have hy' : (A'.pureQ && B'.pureQ) = true := hy
    obtain ⟨_, _, h₁, A₀, B₀, ⟨_, a, kA, cA⟩, ⟨_, b, kB, cB⟩, hv⟩ := h
    obtain ⟨_, _, _, A₀', B₀', ⟨_, a', kA', cA'⟩, ⟨_, b', kB', cB'⟩, hv'⟩ := h'
    have c₁ := codeEq_of_univ (ihA (band_left hx') A' (band_left hy') sA hρ kA kA') cA cA'
    have c₂ := codeEq_of_univ (ihB (band_right hx') B' (band_right hy') sB hρ kB kB') cB cB'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_univIn h₁ _ (M.sumCode_congr _ _ c₁ c₂)) hv')
  | inl l A B a ihA ihB iha =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l₀ A' B' a'
    injection hs with _ el sA sB sa
    subst el
    have hx' : ((A.pureQ && B.pureQ) && a.pureQ) = true := hx
    have hy' : ((A'.pureQ && B'.pureQ) && a'.pureQ) = true := hy
    obtain ⟨_, _, A₀, B₀, y, ⟨_, a₁, kA, cA⟩, ⟨_, b₁, kB, cB⟩, ky, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', y', ⟨_, a₁', kA', cA'⟩, ⟨_, b₁', kB', cB'⟩, ky', hv'⟩ := h'
    have c₁ := codeEq_of_univ (ihA (band_left (band_left hx')) A' (band_left (band_left hy')) sA
      hρ kA kA') cA cA'
    have c₂ := codeEq_of_univ (ihB (band_right (band_left hx')) B' (band_right (band_left hy'))
      sB hρ kB kB') cB cB'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr
      (inl_related c₁ c₂ (valueRel_iff.mp (iha (band_right hx') a' (band_right hy') sa hρ ky ky'))))
      hv')
  | inr l A B b ihA ihB iha =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l₀ A' B' b'
    injection hs with _ el sA sB sb
    subst el
    have hx' : ((A.pureQ && B.pureQ) && b.pureQ) = true := hx
    have hy' : ((A'.pureQ && B'.pureQ) && b'.pureQ) = true := hy
    obtain ⟨_, _, A₀, B₀, y, ⟨_, a₁, kA, cA⟩, ⟨_, b₁, kB, cB⟩, ky, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', y', ⟨_, a₁', kA', cA'⟩, ⟨_, b₁', kB', cB'⟩, ky', hv'⟩ := h'
    have c₁ := codeEq_of_univ (ihA (band_left (band_left hx')) A' (band_left (band_left hy')) sA
      hρ kA kA') cA cA'
    have c₂ := codeEq_of_univ (ihB (band_right (band_left hx')) B' (band_right (band_left hy'))
      sB hρ kB kB') cB cB'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr
      (inr_related c₁ c₂ (valueRel_iff.mp (iha (band_right hx') b' (band_right hy') sb hρ ky ky'))))
      hv')
  | sumRec l l' A B C c₁ c₂ e ihA ihB ihC ihc₁ ihc₂ ihe =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l₀ l₀' A' B' C' c₁' c₂' e'
    injection hs with _ el el' sA sB sC sc₁ sc₂ se
    subst el el'
    have hx' : (((((A.pureQ && B.pureQ) && C.pureQ) && c₁.pureQ) && c₂.pureQ) && e.pureQ) = true := hx
    have hy' : (((((A'.pureQ && B'.pureQ) && C'.pureQ) && c₁'.pureQ) && c₂'.pureQ) && e'.pureQ) = true :=
      hy
    obtain ⟨h₀, hl, A₀, B₀, S₀, cS, C₀, s, ⟨_, a, kA, cA⟩, ⟨_, b, kB, cB⟩, hC, ke, v, k₁, k₂, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', S₀', cS', C₀', s', ⟨_, a', kA', cA'⟩, ⟨_, b', kB', cB'⟩, hC', ke', v', k₁',
      k₂', hv'⟩ := h'
    have cc₁ := codeEq_of_univ (ihA (band_left (band_left (band_left (band_left (band_left hx'))))) A'
      (band_left (band_left (band_left (band_left (band_left hy'))))) sA hρ kA kA') cA cA'
    have cc₂ := codeEq_of_univ (ihB (band_right (band_left (band_left (band_left (band_left hx')))))
      B' (band_right (band_left (band_left (band_left (band_left hy'))))) sB hρ kB kB') cB cB'
    have es : Related (M.C.S p) s s' :=
      valueRel_iff.mp (ihe (band_right hx') e' (band_right hy') se hρ ke ke')
    have cC : (M.C.S p).CodeEq (C₀.at s) (C₀'.at s') := by
      obtain ⟨_, c, kc, cc⟩ := hC p (K.refl p) (SheafModel.atR M.C s)
      obtain ⟨_, c', kc', cc'⟩ := hC' p (K.refl p) (SheafModel.atR M.C s')
      exact codeEq_of_univ (ihC (band_right (band_left (band_left (band_left hx')))) C'
        (band_right (band_left (band_left (band_left hy')))) sC (valuationRel_extendValuation (valuationRel_restrictValuation _ hρ)
        (valueRel_iff.mpr (Related.trans (Related.symm (Related.cast _ _)) (Related.trans es (Related.cast _ _))))) kc kc') cc cc'
    have hvv : Related (M.C.S p) v v' := by
      refine Related.trans (Related.cast cC v) (Related.of_eqv (M.separated _
        (M.cov.dense (M.sumCase (h₁ := h₀) (h := hl) ((M.C.S p).cast cS s)).1) _ _ ?_))
      intro q hq hm
      refine hm.elim fun m => ?_
      have r0 : Related (M.C.S q) (M.C.resEl hq s) (M.C.resEl hq ((M.C.S p).cast cS s)) :=
        M.C.resEl_related hq (Related.cast cS s)
      have r0' : Related (M.C.S q) (M.C.resEl hq s') (M.C.resEl hq ((M.C.S p).cast cS s)) :=
        Related.trans (M.C.resEl_related hq (Related.symm es)) r0
      rcases ((M.sumCase (h₁ := h₀) (h := hl) ((M.C.S p).cast cS s)).2 q hq m) with ⟨y, ey⟩ | ⟨y, ey⟩
      · have ry : Related (M.C.S q) y ((M.C.S q).cast (M.C.resU_congr hq cc₁) y) := Related.cast _ y
        have e₁ : Related (M.C.S q) (M.C.resEl hq s')
            (M.inlEl (h₁ := h₀) (h := hl) (B := M.C.resU hq B₀') ((M.C.S q).cast (M.C.resU_congr hq cc₁) y)) :=
          Related.trans r0' (Related.trans ey (M.inlEl_related h₀ hl (M.C.resU_congr hq cc₂) _ _ ry))
        have k := ihc₁ (band_right (band_left (band_left hx'))) c₁'
          (band_right (band_left (band_left hy'))) sc₁ (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr ry))
          (k₁ q hq y (Related.trans r0 ey)) (k₁' q hq _ e₁)
        exact Related.eqv (Related.trans (M.C.resEl_related hq (Related.symm (Related.cast cC v))) (valueRel_iff.mp k))
      · have ry : Related (M.C.S q) y ((M.C.S q).cast (M.C.resU_congr hq cc₂) y) := Related.cast _ y
        have e₂ : Related (M.C.S q) (M.C.resEl hq s')
            (M.inrEl (h₁ := h₀) (h := hl) (A := M.C.resU hq A₀') ((M.C.S q).cast (M.C.resU_congr hq cc₂) y)) :=
          Related.trans r0' (Related.trans ey (M.inrEl_related h₀ hl (M.C.resU_congr hq cc₁) _ _ ry))
        have k := ihc₂ (band_right (band_left hx')) c₂' (band_right (band_left hy')) sc₂
          (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr ry)) (k₂ q hq y (Related.trans r0 ey)) (k₂' q hq _ e₂)
        exact Related.eqv (Related.trans (M.C.resEl_related hq (Related.symm (Related.cast cC v))) (valueRel_iff.mp k))
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr hvv) hv')
  | unit l =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try (injection hs; done)
    injection hs with _ el
    subst el
    obtain ⟨_, _, _, hv⟩ := h
    obtain ⟨_, _, _, hv'⟩ := h'
    exact valueRel_trans (valueRel_symm hv) hv'
  | star l =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try (injection hs; done)
    injection hs with _ el
    subst el
    obtain ⟨_, _, hv⟩ := h
    obtain ⟨_, _, hv'⟩ := h'
    exact valueRel_trans (valueRel_symm hv) hv'
  | sig l₁ l₂ A B ihA ihB =>
    fragment_absurd
  | pair l₁ l₂ A B a b ihA ihB iha ihb =>
    fragment_absurd
  | fst l₁ l₂ A B e ihA ihB ihe =>
    fragment_absurd
  | snd l₁ l₂ A B e ihA ihB ihe =>
    fragment_absurd
  | _ => intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h; exact (h : False).elim

end Den

end SheafModel
