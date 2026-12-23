/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Majorant.Valuation

/-!
# The cut by `P` at every shape, as a bounded statement about sets

A closed code is, inside `L`, a pair of the name `n` of a closed skeleton and a valuation `V ∈ U1`.

* `CTables`: the syntactic operations on names as sets of `U1`: `TY` (the state of a closed skeleton of the
  shape `ty`), `APP σ τ` (application, the leaves of the argument shifted by the bound of the function),
  `FST`, `SND`.
* `EvI V m x`: the pair of `m` and `x` is in the evaluation at `V`; by `ev_set3` this is membership in one set.
* `BdI r n V x`: **the internal form of `Bd`**, by recursion on the refined shape. Its quantifiers range over
  the members of the sets `CODE σ`, over `U1`, over the domain or the members of the set in question, and, at a
  sum, over the `y` such that the set in question is the pair of a tag and `y`. Its atoms are membership in the
  tables and in the evaluation, `Merge`, and the operations `Dom`, `app`, `fst`, `snd`, `pr` over `Base`.
* `BdI_iff`: `BdI r (name of s) V x ↔ BdC r (s.map bs) x` when `V` gives the stages of `bs` at the leaves
  of `s`, **for every shape `r`**, by induction on `r`.
* `P_iff_internal`: **`P r x ↔ J (∃ n ∈ CODE r.m, J (∃ V ∈ U1, BdI r n V x))`.**

So the cut of a set by `P r` is the cut by a statement that is bounded in the parameters. The hypotheses are
the ground operations (`Ground`), the tables of the syntax (`Tables`, `CNames`, `CTables`), and `Leaves`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal

open Truth

universe v u

variable [Truth] {S : Type v} {B : Type u}

/-- **The syntactic operations on the names, as sets of `U1`.** -/
structure CTables (M : Ground S B) (tb : Tables M Nat) (cn : CNames M tb) where
  TY : S
  APP : MSh → MSh → S
  FST : MSh → MSh → S
  SND : MSh → MSh → S
  TY_U1 : U1 M.toBase TY
  APP_U1 : ∀ σ τ, U1 M.toBase (APP σ τ)
  FST_U1 : ∀ σ τ, U1 M.toBase (FST σ τ)
  SND_U1 : ∀ σ τ, U1 M.toBase (SND σ τ)
  ty_iff : ∀ t, U1 M.toBase t → (M.mem t TY ↔
    J (∃ k s, IsKp M t (cn.cnum .ty k s) (tb.num (.mk s CEnv.nil))))
  app_iff : ∀ σ τ t, U1 M.toBase t → (M.mem t (APP σ τ) ↔
    J (∃ (k : Nat) (s : Sk Nat [] (.arr σ τ)) (k' : Nat) (s' : Sk Nat [] σ) (pp : S), U1 M.toBase pp ∧
      IsKp M pp (cn.cnum (.arr σ τ) k s) (cn.cnum σ k' s') ∧
      IsKp M t pp (cn.cnum τ (k + k') (.app s (s'.map fun i => i + k)))))
  fst_iff : ∀ σ τ t, U1 M.toBase t → (M.mem t (FST σ τ) ↔
    J (∃ (k : Nat) (s : Sk Nat [] (.prod σ τ)), IsKp M t (cn.cnum (.prod σ τ) k s) (cn.cnum σ k (.fst s))))
  snd_iff : ∀ σ τ t, U1 M.toBase t → (M.mem t (SND σ τ) ↔
    J (∃ (k : Nat) (s : Sk Nat [] (.prod σ τ)), IsKp M t (cn.cnum (.prod σ τ) k s) (cn.cnum τ k (.snd s))))

variable (M : Ground S B) (tb : Tables M Nat) (cn : CNames M tb) (ct : CTables M tb cn)

namespace CTables

theorem dec_ty {k : Nat} {s : Sk Nat [] .ty} {m : S} (hm : U1 M.toBase m)
    (h : InR M ct.TY (cn.cnum .ty k s) m) : J (m = tb.num (.mk s CEnv.nil)) := by
  jobtain ⟨p, hp, hk, hmem⟩ := h
  jobtain ⟨k1, s1, hk1⟩ := (ct.ty_iff p hp).1 hmem
  obtain ⟨e1, e2⟩ := kp_inj M (cn.cnum_U1 _ _ _) hm (cn.cnum_U1 _ _ _) (tb.num_U1 M _) hk hk1
  jobtain es := cn.cnum_inj _ _ _ _ _ e1
  rw [es]
  exact ret e2

theorem enc_ty (k : Nat) (s : Sk Nat [] .ty) : InR M ct.TY (cn.cnum .ty k s) (tb.num (.mk s CEnv.nil)) := by
  obtain ⟨p, hp, hk⟩ := exists_kp M (cn.cnum_U1 .ty k s) (tb.num_U1 M (.mk s CEnv.nil))
  exact ret ⟨p, hp, hk, (ct.ty_iff p hp).2 (ret ⟨k, s, hk⟩)⟩

theorem dec_app {σ τ : MSh} {k : Nat} {s : Sk Nat [] (.arr σ τ)} {k' : Nat} {s' : Sk Nat [] σ} {n'' : S}
    (hn'' : U1 M.toBase n'') (h : InR3 M (ct.APP σ τ) (cn.cnum (.arr σ τ) k s) (cn.cnum σ k' s') n'') :
    J (n'' = cn.cnum τ (k + k') (.app s (s'.map fun i => i + k))) := by
  jobtain ⟨pp, hpp, hk, h⟩ := h
  jobtain ⟨p, hp, hk2, hm⟩ := h
  jobtain ⟨k1, s1, k1', s1', pp1, hpp1, hkk, hkk2⟩ := (ct.app_iff σ τ p hp).1 hm
  obtain ⟨e1, e2⟩ := kp_inj M hpp hn'' hpp1 (cn.cnum_U1 _ _ _) hk2 hkk2
  rw [e1] at hk
  obtain ⟨e3, e4⟩ := kp_inj M (cn.cnum_U1 _ _ _) (cn.cnum_U1 _ _ _) (cn.cnum_U1 _ _ _) (cn.cnum_U1 _ _ _) hk hkk
  jobtain ek := cn.cnum_k _ _ _ _ _ _ e3
  jobtain ek' := cn.cnum_k _ _ _ _ _ _ e4
  jobtain es := cn.cnum_inj _ _ _ _ _ e3
  jobtain es' := cn.cnum_inj _ _ _ _ _ e4
  rw [ek, ek', es, es']
  exact ret e2

theorem enc_app {σ τ : MSh} (k : Nat) (s : Sk Nat [] (.arr σ τ)) (k' : Nat) (s' : Sk Nat [] σ) :
    InR3 M (ct.APP σ τ) (cn.cnum (.arr σ τ) k s) (cn.cnum σ k' s')
      (cn.cnum τ (k + k') (.app s (s'.map fun i => i + k))) := by
  obtain ⟨pp, hpp, hk⟩ := exists_kp M (cn.cnum_U1 (.arr σ τ) k s) (cn.cnum_U1 σ k' s')
  obtain ⟨p, hp, hk2⟩ := exists_kp M hpp (cn.cnum_U1 τ (k + k') (.app s (s'.map fun i => i + k)))
  exact ret ⟨pp, hpp, hk, ret ⟨p, hp, hk2, (ct.app_iff σ τ p hp).2 (ret ⟨k, s, k', s', pp, hpp, hk, hk2⟩)⟩⟩

theorem dec_fst {σ τ : MSh} {k : Nat} {s : Sk Nat [] (.prod σ τ)} {n1 : S} (hn1 : U1 M.toBase n1)
    (h : InR M (ct.FST σ τ) (cn.cnum (.prod σ τ) k s) n1) : J (n1 = cn.cnum σ k (.fst s)) := by
  jobtain ⟨p, hp, hk, hmem⟩ := h
  jobtain ⟨k1, s1, hk1⟩ := (ct.fst_iff σ τ p hp).1 hmem
  obtain ⟨e1, e2⟩ := kp_inj M (cn.cnum_U1 _ _ _) hn1 (cn.cnum_U1 _ _ _) (cn.cnum_U1 _ _ _) hk hk1
  jobtain ek := cn.cnum_k _ _ _ _ _ _ e1
  jobtain es := cn.cnum_inj _ _ _ _ _ e1
  rw [ek, es]
  exact ret e2

theorem enc_fst {σ τ : MSh} (k : Nat) (s : Sk Nat [] (.prod σ τ)) :
    InR M (ct.FST σ τ) (cn.cnum (.prod σ τ) k s) (cn.cnum σ k (.fst s)) := by
  obtain ⟨p, hp, hk⟩ := exists_kp M (cn.cnum_U1 (.prod σ τ) k s) (cn.cnum_U1 σ k (.fst s))
  exact ret ⟨p, hp, hk, (ct.fst_iff σ τ p hp).2 (ret ⟨k, s, hk⟩)⟩

theorem dec_snd {σ τ : MSh} {k : Nat} {s : Sk Nat [] (.prod σ τ)} {n1 : S} (hn1 : U1 M.toBase n1)
    (h : InR M (ct.SND σ τ) (cn.cnum (.prod σ τ) k s) n1) : J (n1 = cn.cnum τ k (.snd s)) := by
  jobtain ⟨p, hp, hk, hmem⟩ := h
  jobtain ⟨k1, s1, hk1⟩ := (ct.snd_iff σ τ p hp).1 hmem
  obtain ⟨e1, e2⟩ := kp_inj M (cn.cnum_U1 _ _ _) hn1 (cn.cnum_U1 _ _ _) (cn.cnum_U1 _ _ _) hk hk1
  jobtain ek := cn.cnum_k _ _ _ _ _ _ e1
  jobtain es := cn.cnum_inj _ _ _ _ _ e1
  rw [ek, es]
  exact ret e2

theorem enc_snd {σ τ : MSh} (k : Nat) (s : Sk Nat [] (.prod σ τ)) :
    InR M (ct.SND σ τ) (cn.cnum (.prod σ τ) k s) (cn.cnum τ k (.snd s)) := by
  obtain ⟨p, hp, hk⟩ := exists_kp M (cn.cnum_U1 (.prod σ τ) k s) (cn.cnum_U1 τ k (.snd s))
  exact ret ⟨p, hp, hk, (ct.snd_iff σ τ p hp).2 (ret ⟨k, s, hk⟩)⟩

end CTables

/-! ## The evaluation, on names -/

/-- **The pair of the name `m` and the set `x` is in the evaluation at the valuation `V`.** -/
def EvI (V m x : S) : Prop := J (∃ p, U1 M.toBase p ∧ (IsKp M p m x ∧ EI M tb V p))

instance (V m x : S) : Closed (EvI M tb V m x) := inferInstanceAs (Closed (J _))

theorem EvI_iff {V : S} (hV : U1 M.toBase V) (q : Clo Nat .ty) {x : S} (hx : U1 M.toBase x) :
    EvI M tb V (tb.num q) x ↔ EvC M.toBase (stV M tb V) q x := by
  constructor
  · intro h
    jobtain ⟨p, hp, hk, h⟩ := h
    exact EI_sound M tb hx hp hk h
  · intro h
    obtain ⟨p, hp, hk⟩ := exists_kp M (tb.num_U1 M q) hx
    exact ret ⟨p, hp, hk, EI_complete M tb hV x q p hx hp hk h⟩

/-- The evaluation of a closed skeleton at a valuation is the evaluation of the code at the bounds. -/
theorem ev_rep {k : Nat} {s : Sk Nat [] .ty} (hs : s.Lt k) {V : S} {bs : Nat → B}
    (hrep : ∀ i, i < k → stV M tb V i = SCls.base M.toBase (bs i)) (x : S) :
    EvC M.toBase (stV M tb V) (.mk s CEnv.nil) x ↔ Ev M.toBase (s.map bs) x := by
  show (Clo.den M.toBase (stV M tb V) (.mk s CEnv.nil)).P x ↔ ((s.map bs).den M.toBase DEnv.nil).P x
  rw [Clo.den_closed, Sk.den_eq_denA, Sk.denA_map, Sk.denA_congr M.toBase hrep s hs]

/-- A member of the class of a closed code is in `U1`. -/
theorem Ev_U1 {c : Sk B [] .ty} {x : S} (h : Ev M.toBase c x) : U1 M.toBase x := by
  jobtain ⟨b, hb⟩ := G_small M.toBase (G.closed M.toBase c)
  exact ret ⟨b, hb x h⟩

/-! ## The internal form of `Bd` -/

/-- **The code with the name `n` and the valuation `V` bounds the set `x`**, by recursion on the refined
shape. -/
def BdI : (r : RSh) → S → S → S → Prop
  | .small, _, _, _ => True
  | .ty, n, V, x => U1 M.toBase x ∧ J (∃ m, U1 M.toBase m ∧ (InR M ct.TY n m ∧ EvI M tb V m x))
  | .arr a b, n, V, f => ∀ n', U1 M.toBase n' → M.mem n' (cn.CODE a.m) → ∀ V', U1 M.toBase V' →
      ∀ y, Dom M.toBase f y → BdI a n' V' y →
      ∀ n'', U1 M.toBase n'' → InR3 M (ct.APP a.m b.m) n n' n'' →
      ∀ V'', U1 M.toBase V'' → Merge M tb cn n V V' V'' → BdI b n'' V'' (M.app f y)
  | .prod a b, n, V, x =>
      (∀ n1, U1 M.toBase n1 → InR M (ct.FST a.m b.m) n n1 → BdI a n1 V (M.fst x)) ∧
      (∀ n2, U1 M.toBase n2 → InR M (ct.SND a.m b.m) n n2 → BdI b n2 V (M.snd x))
  | .sum a b, n, V, x =>
      (∀ y, x = M.pr M.emp y → ∀ n1, U1 M.toBase n1 → InR M (ct.FST a.m b.m) n n1 → BdI a n1 V y) ∧
      (∀ y, x = M.pr M.one y → ∀ n2, U1 M.toBase n2 → InR M (ct.SND a.m b.m) n n2 → BdI b n2 V y)
  | .quot a, n, V, x => J (∃ y, M.mem y x ∧ BdI a n V y)

theorem BdI.cl : ∀ (r : RSh) (n V x : S), Closed (BdI M tb cn ct r n V x)
  | .small, _, _, _ => inferInstanceAs (Closed True)
  | .ty, _, _, x => inferInstanceAs (Closed (U1 M.toBase x ∧ J _))
  | .arr _ b, _, _, f =>
    ⟨fun h n' hn' hc V' hV' y hy hb n'' hn'' ha V'' hV'' hm =>
      (BdI.cl b n'' V'' (M.app f y)).out
        (map (fun g => g n' hn' hc V' hV' y hy hb n'' hn'' ha V'' hV'' hm) h)⟩
  | .prod a b, n, V, x =>
    have : ∀ n V x, Closed (BdI M tb cn ct a n V x) := BdI.cl a
    have : ∀ n V x, Closed (BdI M tb cn ct b n V x) := BdI.cl b
    inferInstanceAs (Closed (
      (∀ n1, U1 M.toBase n1 → InR M (ct.FST a.m b.m) n n1 → BdI M tb cn ct a n1 V (M.fst x)) ∧
      (∀ n2, U1 M.toBase n2 → InR M (ct.SND a.m b.m) n n2 → BdI M tb cn ct b n2 V (M.snd x))))
  | .sum a b, n, V, x =>
    have : ∀ n V x, Closed (BdI M tb cn ct a n V x) := BdI.cl a
    have : ∀ n V x, Closed (BdI M tb cn ct b n V x) := BdI.cl b
    inferInstanceAs (Closed (
      (∀ y, x = M.pr M.emp y → ∀ n1, U1 M.toBase n1 → InR M (ct.FST a.m b.m) n n1 →
        BdI M tb cn ct a n1 V y) ∧
      (∀ y, x = M.pr M.one y → ∀ n2, U1 M.toBase n2 → InR M (ct.SND a.m b.m) n n2 →
        BdI M tb cn ct b n2 V y)))
  | .quot _, _, _, _ => inferInstanceAs (Closed (J _))

/-- **The internal form of `Bd` is `Bd`**, at every shape: for the name of a closed skeleton `s` with leaves
below `k`, and a valuation that gives the stages of the bounds `bs` at these leaves. -/
theorem BdI_iff (lv : Leaves M) : ∀ (r : RSh) (k : Nat) (s : Sk Nat [] r.m) (V : S) (bs : Nat → B) (x : S),
    s.Lt k → U1 M.toBase V → (∀ i, i < k → stV M tb V i = SCls.base M.toBase (bs i)) →
    (BdI M tb cn ct r (cn.cnum r.m k s) V x ↔ BdC M.toBase r (s.map bs) x)
  | .small, _, _, _, _, _, _, _, _ => Iff.rfl
  | .ty, k, s, V, bs, x, hs, hV, hrep => by
    constructor
    · rintro ⟨hx, h⟩
      show Ev M.toBase (s.map bs) x
      have : Closed (Ev M.toBase (s.map bs) x) := ((s.map bs).den M.toBase DEnv.nil).cl x
      jobtain ⟨m, hm, hty, hev⟩ := h
      jobtain e := ct.dec_ty M tb cn hm hty
      rw [e] at hev
      exact (ev_rep M tb hs hrep x).1 ((EvI_iff M tb hV _ hx).1 hev)
    · intro h
      have h : Ev M.toBase (s.map bs) x := h
      have hx := Ev_U1 M h
      exact ⟨hx, ret ⟨_, tb.num_U1 M _, ct.enc_ty M tb cn k s,
        (EvI_iff M tb hV _ hx).2 ((ev_rep M tb hs hrep x).2 h)⟩⟩
  | .arr a b, k, s, V, bs, f, hs, hV, hrep => by
    have : Inhabited B := ⟨M.b0⟩
    -- the skeleton of an application, its bound, its bounds, its valuation
    have hLt : ∀ {k' : Nat} {s' : Sk Nat [] a.m}, s'.Lt k' →
        (Sk.app s (s'.map fun i => i + k)).Lt (k + k') := fun hs' =>
      ⟨Sk.Lt.mono (Nat.le_add_right k _) s hs, Sk.Lt.shift k _ hs'⟩
    have hmap : ∀ (s' : Sk Nat [] a.m) (bs' : Nat → B),
        (Sk.app s (s'.map fun i => i + k)).map (fun i => if i < k then bs i else bs' (i - k)) =
          .app (s.map bs) (s'.map bs') := by
      intro s' bs'
      have e1 : s.map (fun i => if i < k then bs i else bs' (i - k)) = s.map bs :=
        Sk.map_congr (fun i hi => by simp only [hi, ite_true]) s hs
      have e2 : (s'.map fun i => i + k).map (fun i => if i < k then bs i else bs' (i - k)) = s'.map bs' := by
        rw [Sk.map_map]
        refine congrArg (fun f => Sk.map f s') (funext fun i => ?_)
        have h1 : ¬ i + k < k := Nat.not_lt.2 (Nat.le_add_left k i)
        show (if i + k < k then bs (i + k) else bs' (i + k - k)) = bs' i
        simp only [h1, ite_false, Nat.add_sub_cancel]
      show Sk.app (s.map _) ((s'.map fun i => i + k).map _) = _
      rw [e1, e2]
    have hrep2 : ∀ {k' : Nat} {V' V'' : S} {bs' : Nat → B},
        (∀ i, i < k' → stV M tb V' i = SCls.base M.toBase (bs' i)) →
        Merge M tb cn (cn.cnum (.arr a.m b.m) k s) V V' V'' → ∀ i, i < k + k' →
          stV M tb V'' i = SCls.base M.toBase (if i < k then bs i else bs' (i - k)) := by
      intro k' V' V'' bs' hrep' hmerge i hi
      rcases Nat.lt_or_ge i k with hik | hik
      · simp only [hik, ite_true]
        rw [← hrep i hik]
        exact stV_congr M tb fun l hl => hmerge.1 _ (tb.numA_U1 i) (cn.enc_lo M tb _ k s hik) l hl
      · have hlt : i - k < k' := Nat.sub_lt_left_of_lt_add hik hi
        simp only [Nat.not_lt.2 hik, ite_false]
        rw [← hrep' (i - k) hlt]
        have h1 := hmerge.2 _ (tb.numA_U1 (i - k)) _ (tb.numA_U1 (i - k + k))
          (cn.enc_sh M tb _ k s (i - k))
        rw [Nat.sub_add_cancel hik] at h1
        exact stV_congr M tb fun l hl => h1 l hl
    constructor
    · intro h c' y hy hbc
      obtain ⟨k', s', bs', hs', rfl⟩ := Sk.abs c'
      obtain ⟨V', hV', hrep', _⟩ := exists_val M tb bs' k'
      have hbi := (BdI_iff lv a k' s' V' bs' y hs' hV' hrep').2 hbc
      obtain ⟨V'', hV'', hmerge⟩ := exists_merge M tb cn (cn.cnum_U1 (.arr a.m b.m) k s) hV hV'
      have h2 := h _ (cn.cnum_U1 _ k' s') (cn.cnum_mem _ k' s' hs') V' hV' y hy hbi _
        (cn.cnum_U1 _ (k + k') _) (ct.enc_app M tb cn k s k' s') V'' hV'' hmerge
      have h3 := (BdI_iff lv b (k + k') _ V'' _ _ (hLt hs') hV'' (hrep2 hrep' hmerge)).1 h2
      rw [hmap] at h3
      exact h3
    · intro h n' hn' hn'c V' hV' y hy hbi n'' hn'' happ V'' hV'' hmerge
      have := BdI.cl M tb cn ct b n'' V'' (M.app f y)
      jobtain ⟨k', s', hs', e⟩ := cn.code_iff _ n' hn'c
      rw [e] at hbi happ
      jobtain ⟨bs', hrep'⟩ := leaf_rep M tb lv hV'
      have hbc := (BdI_iff lv a k' s' V' bs' y hs' hV' fun i _ => hrep' i).1 hbi
      have h1 := h (s'.map bs') y hy hbc
      jobtain e2 := ct.dec_app M tb cn hn'' happ
      rw [e2]
      refine (BdI_iff lv b (k + k') _ V'' _ _ (hLt hs') hV'' (hrep2 (fun i _ => hrep' i) hmerge)).2 ?_
      rw [hmap]
      exact h1
  | .prod a b, k, s, V, bs, x, hs, hV, hrep => by
    refine and_congr ⟨fun h => ?_, fun h n1 hn1 hf => ?_⟩ ⟨fun h => ?_, fun h n2 hn2 hf => ?_⟩
    · exact (BdI_iff lv a k (.fst s) V bs _ hs hV hrep).1 (h _ (cn.cnum_U1 _ _ _) (ct.enc_fst M tb cn k s))
    · have := BdI.cl M tb cn ct a n1 V (M.fst x)
      jobtain e := ct.dec_fst M tb cn hn1 hf
      rw [e]
      exact (BdI_iff lv a k (.fst s) V bs _ hs hV hrep).2 h
    · exact (BdI_iff lv b k (.snd s) V bs _ hs hV hrep).1 (h _ (cn.cnum_U1 _ _ _) (ct.enc_snd M tb cn k s))
    · have := BdI.cl M tb cn ct b n2 V (M.snd x)
      jobtain e := ct.dec_snd M tb cn hn2 hf
      rw [e]
      exact (BdI_iff lv b k (.snd s) V bs _ hs hV hrep).2 h
  | .sum a b, k, s, V, bs, x, hs, hV, hrep => by
    refine and_congr ⟨fun h y e => ?_, fun h y e n1 hn1 hf => ?_⟩ ⟨fun h y e => ?_, fun h y e n2 hn2 hf => ?_⟩
    · exact (BdI_iff lv a k (.fst s) V bs _ hs hV hrep).1
        (h y e _ (cn.cnum_U1 _ _ _) (ct.enc_fst M tb cn k s))
    · have := BdI.cl M tb cn ct a n1 V y
      jobtain e' := ct.dec_fst M tb cn hn1 hf
      rw [e']
      exact (BdI_iff lv a k (.fst s) V bs _ hs hV hrep).2 (h y e)
    · exact (BdI_iff lv b k (.snd s) V bs _ hs hV hrep).1
        (h y e _ (cn.cnum_U1 _ _ _) (ct.enc_snd M tb cn k s))
    · have := BdI.cl M tb cn ct b n2 V y
      jobtain e' := ct.dec_snd M tb cn hn2 hf
      rw [e']
      exact (BdI_iff lv b k (.snd s) V bs _ hs hV hrep).2 (h y e)
  | .quot a, k, s, V, bs, x, hs, hV, hrep =>
    J_congr (exists_congr fun y => and_congr Iff.rfl (BdI_iff lv a k s V bs y hs hV hrep))

/-- **The cut by `P`, inside `L`, at every shape**: a set is a member at the shape `r` iff the name of a
closed skeleton of the shape `r.m` and a valuation of `U1` bound it. -/
theorem P_iff_internal (lv : Leaves M) (r : RSh) (x : S) : P M.toBase r x ↔
    J (∃ n, M.mem n (cn.CODE r.m) ∧ J (∃ V, U1 M.toBase V ∧ BdI M tb cn ct r n V x)) := by
  have : Inhabited B := ⟨M.b0⟩
  rw [P_iff_code]
  constructor
  · intro h
    jobtain ⟨c, hc⟩ := h
    obtain ⟨k, s, bs, hs, rfl⟩ := Sk.abs c
    obtain ⟨V, hV, hrep, _⟩ := exists_val M tb bs k
    exact ret ⟨_, cn.cnum_mem _ k s hs, ret ⟨V, hV, (BdI_iff M tb cn ct lv r k s V bs x hs hV hrep).2 hc⟩⟩
  · intro h
    jobtain ⟨n, hn, h⟩ := h
    jobtain ⟨V, hV, hb⟩ := h
    jobtain ⟨k, s, hs, e⟩ := cn.code_iff _ n hn
    rw [e] at hb
    jobtain ⟨bs, hrep⟩ := leaf_rep M tb lv hV
    exact ret ⟨s.map bs, (BdI_iff M tb cn ct lv r k s V bs x hs hV fun i _ => hrep i).1 hb⟩

/-! ## Three shapes, written out -/

/-- The shape `ty`: membership in the evaluation. -/
theorem BdI_ty (n V x : S) : BdI M tb cn ct .ty n V x ↔
    U1 M.toBase x ∧ J (∃ m, U1 M.toBase m ∧ (InR M ct.TY n m ∧ EvI M tb V m x)) := Iff.rfl

/-- The shape `ty ⇒ ty`. -/
theorem BdI_arr (n V f : S) : BdI M tb cn ct (.arr .ty .ty) n V f ↔
    ∀ n', U1 M.toBase n' → M.mem n' (cn.CODE .ty) → ∀ V', U1 M.toBase V' →
      ∀ y, Dom M.toBase f y → BdI M tb cn ct .ty n' V' y →
      ∀ n'', U1 M.toBase n'' → InR3 M (ct.APP .ty .ty) n n' n'' →
      ∀ V'', U1 M.toBase V'' → Merge M tb cn n V V' V'' → BdI M tb cn ct .ty n'' V'' (M.app f y) := Iff.rfl

/-- The shape `(ty ⇒ ty) ⇒ ty`. -/
theorem BdI_arr2 (n V F : S) : BdI M tb cn ct (.arr (.arr .ty .ty) .ty) n V F ↔
    ∀ n', U1 M.toBase n' → M.mem n' (cn.CODE (.arr .ty .ty)) → ∀ V', U1 M.toBase V' →
      ∀ g, Dom M.toBase F g → BdI M tb cn ct (.arr .ty .ty) n' V' g →
      ∀ n'', U1 M.toBase n'' → InR3 M (ct.APP (.arr .ty .ty) .ty) n n' n'' →
      ∀ V'', U1 M.toBase V'' → Merge M tb cn n V V' V'' → BdI M tb cn ct .ty n'' V'' (M.app F g) := Iff.rfl

theorem P_ty_internal (lv : Leaves M) (x : S) : P M.toBase .ty x ↔
    J (∃ n, M.mem n (cn.CODE .ty) ∧ J (∃ V, U1 M.toBase V ∧ BdI M tb cn ct .ty n V x)) :=
  P_iff_internal M tb cn ct lv .ty x

theorem P_arr_internal (lv : Leaves M) (f : S) : P M.toBase (.arr .ty .ty) f ↔
    J (∃ n, M.mem n (cn.CODE (.arr .ty .ty)) ∧ J (∃ V, U1 M.toBase V ∧ BdI M tb cn ct (.arr .ty .ty) n V f)) :=
  P_iff_internal M tb cn ct lv (.arr .ty .ty) f

theorem P_arr2_internal (lv : Leaves M) (F : S) : P M.toBase (.arr (.arr .ty .ty) .ty) F ↔
    J (∃ n, M.mem n (cn.CODE (.arr (.arr .ty .ty) .ty)) ∧
      J (∃ V, U1 M.toBase V ∧ BdI M tb cn ct (.arr (.arr .ty .ty) .ty) n V F)) :=
  P_iff_internal M tb cn ct lv (.arr (.arr .ty .ty) .ty) F

end Constructive
