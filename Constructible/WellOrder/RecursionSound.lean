/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.Recursion

/-!
# Soundness of the recursion formula of `<_L`

`L.seqSem_sound`: in a limit stage `L_δ` above `ω` holding the code set `K` and the code order
`E`, if `L.SeqSem` holds of `H, b ∈ L_δ` then every value `(M, R)` of `H` at an ordinal
`ordL w ∈ b` is `(L_w, <_L ∩ L_w²)`: `M = L_w` and `R` is exactly `<_L` on `L_w`. The proof is an
induction along `W`: the zero clause at the least stage, `L.ltStepF_sound` at successors, the
union clause at limits.

Counterpart: Devlin, *Constructibility*, II.3; Jech, *Set Theory*, Theorem 13.18.
-/

namespace Constructible.Hierarchy

universe u

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

include em noLast in
/-- The components of a pair in a stage lie in that stage. -/
theorem pair_stage {δ : W} {p a c : L o} (hp : stageLt o δ p) (hpair : IsPair o p a c) :
    stageLt o δ a ∧ stageLt o δ c := by
  obtain ⟨sg, hsg⟩ := exists_single o em noLast a
  have hsp : mem o sg p := (hpair sg).2 (Or.inl hsg)
  obtain ⟨u, hu, hcu⟩ := double_mem_pair em noLast hpair
  exact ⟨trans_stage o (trans_stage o hp hsp) ((hsg a).2 rfl),
    trans_stage o (trans_stage o hp hu) hcu⟩

include em noLast in
/-- The argument and the value of a relation in a stage lie in that stage. -/
theorem rel_stage {δ : W} {H a c : L o} (hH : stageLt o δ H) (h : Rel o H a c) :
    stageLt o δ a ∧ stageLt o δ c := by
  obtain ⟨p, hp, hpair⟩ := h
  exact pair_stage em noLast (trans_stage o hH hp) hpair

include em in
/-- Every member of `ordL w` is `ordL v` for some `v < w`. -/
theorem exists_of_mem_ordL {w : W} {x : L o} (h : mem o x (ordL o w)) : ∃ v, o.lt v w ∧ x = ordL o v := by
  obtain ⟨hxw, hxO⟩ := (mem_ordL o em w x).1 h
  exact (ordAt o em w).2 x hxO hxw

include em in
/-- If `ordL w` lies in `L_δ`, then `w < δ`. -/
theorem lt_of_ordL_stage {w δ : W} (h : stageLt o δ (ordL o w)) : o.lt w δ := by
  obtain ⟨v, hv, he⟩ := (ordAt o em δ).2 _ (isOrd_ordL o em w) h
  rw [ordL_injective o em he]
  exact hv

include em noLast in
/-- **Soundness of the recursion of `<_L`**: in a limit stage `L_δ` above `ω` holding `K`, `E`,
`H` and `b`, with `K` the code set and `E` the code order, `L.SeqSem` of `(H, b)` gives, for every
`ordL w ∈ b` and every value `(M, R)` of `H` at `ordL w`, `M = L_w` and `R` exactly `<_L` on
`L_w`. -/
theorem seqSem_sound {K : L o} (hK : ∀ d, mem o d K ↔ ∃ φ, IsCode S d φ)
    {E : L o} (hE : ∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
      Form.lt φ ψ)
    {δ : W} (hδ : o.IsLimit δ) (hom : o.lt S.om δ) (hKδ : stageLt o δ K) (hEδ : stageLt o δ E)
    {H b : L o} (hHδ : stageLt o δ H) (hbδ : stageLt o δ b) (hS : SeqSem S (stageLt o δ) K E H b) :
    ∀ w, mem o (ordL o w) b → ∀ z M R, Rel o H (ordL o w) z → IsPair o z M R →
      M = stageSet o w ∧ ExactLt w R := by
  obtain ⟨hord, htot, hstep⟩ := hS
  intro w
  induction w using wfInduction o.wf with
  | _ w ih =>
    intro hwb z M R hrel hpair
    have hγδ : stageLt o δ (ordL o w) := trans_stage o hbδ hwb
    have hwδ : o.lt w δ := lt_of_ordL_stage em hγδ
    have hzδ : stageLt o δ z := (rel_stage em noLast hHδ hrel).2
    obtain ⟨hMδ, hRδ⟩ := pair_stage em noLast hzδ hpair
    obtain ⟨-, hsucc, hlim⟩ := hstep (ordL o w) hγδ z hzδ M hMδ R hRδ hrel hpair
    have hsub : ∀ v, o.lt v w → mem o (ordL o v) b :=
      fun v hv => hord.1 (ordL o w) (ordL o v) ((ordL_mem_iff o em v w).2 hv) hwb
    -- the earlier values, by the induction hypothesis
    have key : ∀ γ' z' M' R', mem o γ' (ordL o w) → Rel o H γ' z' → IsPair o z' M' R' →
        ∃ v, o.lt v w ∧ γ' = ordL o v ∧ M' = stageSet o v ∧ ExactLt v R' := by
      intro γ' z' M' R' hγ' hrel' hpair'
      obtain ⟨v, hv, rfl⟩ := exists_of_mem_ordL em hγ'
      obtain ⟨h1, h2⟩ := ih v hv (hsub v hv) z' M' R' hrel' hpair'
      exact ⟨v, hv, rfl, h1, h2⟩
    have cover : ∀ v, o.lt v w → ∃ z', stageLt o δ z' ∧ ∃ M', stageLt o δ M' ∧
        ∃ R', stageLt o δ R' ∧ Rel o H (ordL o v) z' ∧ IsPair o z' M' R' :=
      fun v hv => htot (ordL o v) (ordL_stage o (o.trans hv hwδ)) (hsub v hv)
    rcases stage_cases em w with hmin | ⟨w', hw'⟩ | ⟨hl, -⟩
    · -- the least stage
      have hnone : ∀ x, ¬ mem o x (ordL o w) := fun x hx => by
        obtain ⟨v, hv, -⟩ := exists_of_mem_ordL em hx
        exact hmin v hv
      obtain ⟨hM', hR'⟩ := hlim fun ⟨γ', _, h, _⟩ => hnone γ' h
      have hempty : ∀ x, ¬ stageLt o w x := fun x ⟨n, _, hn⟩ => hmin _ hn
      refine ⟨ext o _ _ fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun p => ⟨fun hp => ?_, ?_⟩⟩
      · obtain ⟨γ', -, -, -, -, -, -, -, hγ', -⟩ := (hM' x (trans_stage o hMδ hx)).1 hx
        exact absurd hγ' (hnone γ')
      · exact absurd ((mem_stageSet o w x).1 hx) (hempty x)
      · obtain ⟨γ', -, -, -, -, -, -, -, hγ', -⟩ := (hR' p (trans_stage o hRδ hp)).1 hp
        exact absurd hγ' (hnone γ')
      · rintro ⟨x, -, hx, -⟩
        exact absurd hx (hempty x)
    · -- a successor stage
      have hss : IsSuccSet o (ordL o w') (ordL o w) := fun x => ordL_succ o em hw' x
      obtain ⟨z', hz', M', hM'δ, R', hR'δ, hrel', hpair'⟩ := cover w' hw'.1
      obtain ⟨rfl, hR'⟩ := ih w' hw'.1 (hsub w' hw'.1) z' M' R' hrel' hpair'
      have hF := hsucc (ordL o w') (ordL_stage o (o.trans hw'.1 hwδ)) z' hz' (stageSet o w') hM'δ
        R' hR'δ ((ordL_mem_iff o em w' w).2 hw'.1) hss hrel' hpair'
      exact ltStepF_sound em noLast S hK hE hδ hom hw' hwδ hKδ hEδ hR' hR'δ hRδ hMδ hF
    · -- a limit stage
      have hns : ¬ ∃ γ', stageLt o δ γ' ∧ mem o γ' (ordL o w) ∧ IsSuccSet o γ' (ordL o w) := by
        rintro ⟨γ', -, hγ', hss⟩
        obtain ⟨v, hv, rfl⟩ := exists_of_mem_ordL em hγ'
        have hs := isSucc_of_succSet em hss
        obtain ⟨v', hvv', hv'w⟩ := hl v hv
        rcases hs.2 v' hv'w with h1 | h1
        · exact o.irrefl _ (o.trans hvv' h1)
        · subst h1
          exact o.irrefl _ hvv'
      obtain ⟨hM', hR'⟩ := hlim hns
      have up : ∀ {v : W} {x : L o}, o.lt v w → stageLt o v x → stageLt o w x :=
        fun hv hx => stageLt_mono o (o.le_of_lt hv) hx
      refine ⟨ext o _ _ fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun p => ⟨fun hp => ?_, ?_⟩⟩
      · obtain ⟨γ', -, z', -, M', -, R', -, hγ', hrel', hpair', hxM'⟩ :=
          (hM' x (trans_stage o hMδ hx)).1 hx
        obtain ⟨v, hv, -, rfl, -⟩ := key γ' z' M' R' hγ' hrel' hpair'
        exact stageSet_mono (o.le_of_lt hv) hxM'
      · obtain ⟨v, hv, hxv⟩ := (stageSet_limit o hl x).1 hx
        obtain ⟨z', hz', M', hM'δ, R', hR'δ, hrel', hpair'⟩ := cover v hv
        obtain ⟨v', -, he, rfl, -⟩ := key (ordL o v) z' M' R' ((ordL_mem_iff o em v w).2 hv) hrel'
          hpair'
        obtain rfl := ordL_injective o em he
        exact (hM' x (trans_stage o (stageSet_stage o hwδ) hx)).2
          ⟨ordL o v, ordL_stage o (o.trans hv hwδ), z', hz', _, hM'δ, R', hR'δ,
            (ordL_mem_iff o em v w).2 hv, hrel', hpair', hxv⟩
      · obtain ⟨γ', -, z', -, M', -, R', -, hγ', hrel', hpair', hpR'⟩ :=
          (hR' p (trans_stage o hRδ hp)).1 hp
        obtain ⟨v, hv, -, -, hR'v⟩ := key γ' z' M' R' hγ' hrel' hpair'
        obtain ⟨x, y, hx, hy, hpxy, hlt⟩ := (hR'v p).1 hpR'
        exact ⟨x, y, up hv hx, up hv hy, hpxy, hlt⟩
      · rintro ⟨x, y, hx, hy, hpxy, hlt⟩
        obtain ⟨v, hv, hxv, hyv⟩ := lim_stage2 o hl hx hy
        obtain ⟨z', hz', M', hM'δ, R', hR'δ, hrel', hpair'⟩ := cover v hv
        obtain ⟨v', -, he, -, hR'v⟩ := key (ordL o v) z' M' R' ((ordL_mem_iff o em v w).2 hv)
          hrel' hpair'
        obtain rfl := ordL_injective o em he
        have hpR' : mem o p R' := (hR'v p).2 ⟨x, y, hxv, hyv, hpxy, hlt⟩
        exact (hR' p (trans_stage o hR'δ hpR')).2
          ⟨ordL o v, ordL_stage o (o.trans hv hwδ), z', hz', M', hM'δ, R', hR'δ,
            (ordL_mem_iff o em v w).2 hv, hrel', hpair', hpR'⟩

end L

end Constructible.Hierarchy
