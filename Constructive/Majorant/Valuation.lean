/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Majorant.EvaluationSet

/-!
# Valuations, and the leaves of a code as sets

A code is a skeleton (numbered leaves) with a bound at each leaf. Inside `L` the stages at the leaves are given by
a **valuation**, a set `V` of `U1` (`stV` in `Constructive.Majorant.EvaluationSet`). This file relates valuations
and the assignments `bs : Nat → B` of bounds to the leaves.

* `Sk.denA_map`, `Sk.denA_congr`, `SCls.ext'`: the denotation and the leaves.
* `exists_val`: **every assignment of bounds to the leaves below `k` is given by a valuation of `U1`**
  (finitely many pairs, adjoined one at a time by separation).
* `Leaves M`: **every transitive class that is a set and lies in the stage of a bound is the stage of a bound.**
  This is a condition on the type `B` of bounds of the instance. It holds if a bound is a transitive set
  together with a datum that bounds it (`Constructive.Majorant.Leaves`); it is not known for the bounds `Dat` of
  `Constructive.Bound.Next`.
* `leaf_rep`: under `Leaves`, **every valuation of `U1` is an assignment of bounds**, under the modality. One
  datum serves all leaves, so no sequence of data is chosen.
* `CNames`: the names of the closed skeletons of every shape, with their bounds `k`; the tables `LO`, `SH`.
* `Merge n V V' V''`, `exists_merge`: the valuation for an application: `V` at the leaves below the bound of
  `n`, `V'` shifted above.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal

open Truth

universe v u w w'

variable [Truth] {S : Type v} {B : Type u}

/-! ## Classes and leaves -/

theorem SCls.ext' {M : Base S B} {D E : SCls M} (h : ∀ x, D.P x ↔ E.P x) : D = E := by
  obtain ⟨P, c, t⟩ := D
  obtain ⟨P', c', t'⟩ := E
  have e : P = P' := funext fun x => propext (h x)
  subst e
  rfl

/-- The denotation after a change of the leaves. -/
theorem Sk.denA_map (M : Base S B) {A : Type w} {A' : Type w'} (st : A' → SCls M) (f : A → A') :
    ∀ {Γ : List MSh} {σ : MSh} (s : Sk A Γ σ) (δ : DEnv M Γ),
      (s.map f).denA M st δ = s.denA M (fun a => st (f a)) δ
  | _, _, .var _, _ => rfl
  | _, _, .lam b, δ => funext fun n => Sk.denA_map M st f b (δ.cons n)
  | _, _, .app g a, δ => by
    show (g.map f).denA M st δ ((a.map f).denA M st δ) = _
    rw [Sk.denA_map M st f g δ, Sk.denA_map M st f a δ]
    rfl
  | _, _, .wk c, δ => Sk.denA_map M st f c δ.tail
  | _, _, .star, _ => rfl
  | _, _, .base _, _ => rfl
  | _, _, .nxt c, δ => congrArg (SCls.nxt M) (Sk.denA_map M st f c δ)
  | _, σ, .sup2 a b, δ => by
    show dsup2 M σ ((a.map f).denA M st δ) ((b.map f).denA M st δ) = _
    rw [Sk.denA_map M st f a δ, Sk.denA_map M st f b δ]
    rfl
  | _, σ, .iter z s, δ => by
    show dsupN M σ (itr ((s.map f).denA M st δ) ((z.map f).denA M st δ)) = _
    rw [Sk.denA_map M st f z δ, Sk.denA_map M st f s δ]
    rfl
  | _, _, .pair a b, δ => by
    show ((a.map f).denA M st δ, (b.map f).denA M st δ) = _
    rw [Sk.denA_map M st f a δ, Sk.denA_map M st f b δ]
    rfl
  | _, _, .fst p, δ => congrArg Prod.fst (Sk.denA_map M st f p δ)
  | _, _, .snd p, δ => congrArg Prod.snd (Sk.denA_map M st f p δ)
  | _, _, .bot _, _ => rfl

/-- The denotation reads only the classes at the leaves. -/
theorem Sk.denA_congr (M : Base S B) {k : Nat} {st st' : Nat → SCls M} (h : ∀ i, i < k → st i = st' i) :
    ∀ {Γ : List MSh} {σ : MSh} (s : Sk Nat Γ σ), s.Lt k → ∀ δ : DEnv M Γ, s.denA M st δ = s.denA M st' δ
  | _, _, .var _, _, _ => rfl
  | _, _, .lam b, hs, δ => funext fun n => Sk.denA_congr M h b hs (δ.cons n)
  | _, _, .app f a, hs, δ => by
    show f.denA M st δ (a.denA M st δ) = f.denA M st' δ (a.denA M st' δ)
    rw [Sk.denA_congr M h f hs.1 δ, Sk.denA_congr M h a hs.2 δ]
  | _, _, .wk c, hs, δ => Sk.denA_congr M h c hs δ.tail
  | _, _, .star, _, _ => rfl
  | _, _, .base i, hs, _ => h i hs
  | _, _, .nxt c, hs, δ => congrArg (SCls.nxt M) (Sk.denA_congr M h c hs δ)
  | _, σ, .sup2 a b, hs, δ => by
    show dsup2 M σ (a.denA M st δ) (b.denA M st δ) = dsup2 M σ (a.denA M st' δ) (b.denA M st' δ)
    rw [Sk.denA_congr M h a hs.1 δ, Sk.denA_congr M h b hs.2 δ]
  | _, σ, .iter z s, hs, δ => by
    show dsupN M σ (itr (s.denA M st δ) (z.denA M st δ)) = dsupN M σ (itr (s.denA M st' δ) (z.denA M st' δ))
    rw [Sk.denA_congr M h z hs.1 δ, Sk.denA_congr M h s hs.2 δ]
  | _, _, .pair a b, hs, δ => by
    show (a.denA M st δ, b.denA M st δ) = (a.denA M st' δ, b.denA M st' δ)
    rw [Sk.denA_congr M h a hs.1 δ, Sk.denA_congr M h b hs.2 δ]
  | _, _, .fst p, hs, δ => congrArg Prod.fst (Sk.denA_congr M h p hs δ)
  | _, _, .snd p, hs, δ => congrArg Prod.snd (Sk.denA_congr M h p hs δ)
  | _, _, .bot _, _, _ => rfl

variable (M : Ground S B) (tb : Tables M Nat)

/-! ## More ground operations: the empty set, adjunction, the components of a pair -/

theorem exists_empty : ∃ e, U1 M.toBase e ∧ ∀ z, M.mem z e → J False := by
  have : ∀ x y : S, Closed (x = y) := M.eqCl
  obtain ⟨e, he⟩ := M.sep' (.neg (.eq 0 0)) [] all_nil
  have h1 : ∀ z, M.mem z e → J False := fun z hz =>
    ((he z).1 hz).2 ((SatR_eq_at (a := z) (b := z) rfl rfl).2 rfl)
  exact ⟨e, U1.of_sub (b := M.b0) fun z hz => absurd' (h1 z hz), h1⟩

theorem exists_adj {V p : S} (hV : U1 M.toBase V) (hp : U1 M.toBase p) :
    ∃ V', U1 M.toBase V' ∧ ∀ z, M.mem z V' ↔ J (M.mem z V ∨ z = p) := by
  have : ∀ x y : S, Closed (x = y) := M.eqCl
  obtain ⟨V', h⟩ := M.sep' (.or (.mem 0 1) (.eq 0 2)) [V, p] (all_cons hV (all_cons hp all_nil))
  have h1 : ∀ z, M.mem z V' ↔ U1 M.toBase z ∧ J (M.mem z V ∨ z = p) := fun z =>
    (h z).trans (and_congr Iff.rfl ((SatR_or _ _ _).trans
      (J_congr (or_congr (SatR_mem_at rfl rfl) (SatR_eq_at rfl rfl)))))
  have h2 : ∀ z, M.mem z V' ↔ J (M.mem z V ∨ z = p) := fun z =>
    ⟨fun hz => ((h1 z).1 hz).2, fun hz => (h1 z).2 ⟨by
      jcases hz with hz | hz
      · exact hV.trans hz
      · exact hz ▸ hp, hz⟩⟩
  refine ⟨V', ?_, h2⟩
  jobtain ⟨b1, hb1⟩ := hV
  jobtain ⟨b2, hb2⟩ := hp
  refine U1.of_sub (b := M.sup2 b1 b2) fun z hz => ?_
  jcases (h2 z).1 hz with e | e
  · exact M.sup2_l _ _ _ (M.st_trans _ _ _ hb1 e)
  · exact e ▸ M.sup2_r _ _ _ hb2

/-- The second component of a pair lies in the stage of the pair. -/
theorem kp_snd_inSt {p a b : S} {b0 : B} (hb : U1 M.toBase b) (h : IsKp M p a b) (hp : M.inSt b0 p) :
    M.inSt b0 b := by
  jobtain ⟨u, _, _, h⟩ := h
  jobtain ⟨w, hw, hup, hpp⟩ := h
  have wp : M.mem w p := (hpp w hw).2 (ret (Or.inr rfl))
  have bw : M.mem b w := (hup b hb).2 (ret (Or.inr rfl))
  exact M.st_trans _ _ _ (M.st_trans _ _ _ hp wp) bw

theorem tr_stS (b : B) : Tr M (M.stS b) := fun u _ hu w _ hw =>
  (M.stS_iff b w).2 (M.st_trans b u w ((M.stS_iff b u).1 hu) hw)

/-- The classes of two valuations at two leaves agree if the valuations have the same sets there. -/
theorem stV_congr {V V' : S} {i j : Nat}
    (h : ∀ l, U1 M.toBase l → (InR M V (tb.numA i) l ↔ InR M V' (tb.numA j) l)) :
    stV M tb V i = stV M tb V' j :=
  SCls.ext' fun _ => jex_congr fun l hl => and_congr (h l hl) Iff.rfl

/-! ## An assignment of bounds to finitely many leaves is a valuation -/

theorem exists_val (bs : Nat → B) : ∀ k : Nat, ∃ V, U1 M.toBase V ∧
    (∀ i, i < k → stV M tb V i = SCls.base M.toBase (bs i)) ∧
    (∀ i, k ≤ i → ∀ l, U1 M.toBase l → InR M V (tb.numA i) l → J False)
  | 0 => by
    obtain ⟨e, he, hem⟩ := exists_empty M
    refine ⟨e, he, fun i hi => absurd hi (Nat.not_lt_zero i), fun i _ l _ h => ?_⟩
    jobtain ⟨p, _, _, hp⟩ := h
    exact hem p hp
  | k + 1 => by
    have : ∀ x y : S, Closed (x = y) := M.eqCl
    obtain ⟨V, hV, h1, h2⟩ := exists_val bs k
    have hl : U1 M.toBase (M.stS (bs k)) := M.stS_U1 _
    obtain ⟨pk, hpk, hkp⟩ := exists_kp M (tb.numA_U1 k) hl
    obtain ⟨V', hV', hV'm⟩ := exists_adj M hV hpk
    have key : ∀ a l, U1 M.toBase a → U1 M.toBase l →
        (InR M V' a l ↔ J (InR M V a l ∨ (a = tb.numA k ∧ l = M.stS (bs k)))) := by
      intro a l ha hl'
      constructor
      · intro h
        jobtain ⟨p, hp, hk, hm⟩ := h
        jcases (hV'm p).1 hm with h | e
        · exact ret (Or.inl (ret ⟨p, hp, hk, h⟩))
        · rw [e] at hk
          exact ret (Or.inr (kp_inj M ha hl' (tb.numA_U1 k) hl hk hkp))
      · intro h
        jcases h with h | ⟨e1, e2⟩
        · jobtain ⟨p, hp, hk, hm⟩ := h
          exact ret ⟨p, hp, hk, (hV'm p).2 (ret (Or.inl hm))⟩
        · refine ret ⟨pk, hpk, ?_, (hV'm pk).2 (ret (Or.inr rfl))⟩
          rw [e1, e2]
          exact hkp
    refine ⟨V', hV', fun i hi => ?_, fun i hi l hl' h => ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | e
      · rw [← h1 i hlt]
        refine stV_congr M tb fun l hl' => (key _ l (tb.numA_U1 i) hl').trans ⟨fun h => ?_, fun h => ret (Or.inl h)⟩
        jcases h with h | ⟨e, _⟩
        · exact h
        · jobtain e' := tb.numA_inj _ _ e
          exact absurd (e' ▸ hlt) (Nat.lt_irrefl _)
      · rw [e]
        refine SCls.ext' fun z => ⟨fun h => ?_, fun h => ?_⟩
        · show M.inSt (bs k) z
          have h : J (∃ l, U1 M.toBase l ∧ (InR M V' (tb.numA k) l ∧ (Tr M l ∧ M.mem z l))) := h
          jobtain ⟨l, hl', hin, _, hz⟩ := h
          jcases (key _ l (tb.numA_U1 k) hl').1 hin with h | ⟨_, e⟩
          · exact absurd' (h2 k (Nat.le_refl k) l hl' h)
          · rw [e] at hz
            exact (M.stS_iff _ _).1 hz
        · exact ret ⟨M.stS (bs k), hl, (key _ _ (tb.numA_U1 k) hl).2 (ret (Or.inr ⟨rfl, rfl⟩)),
            tr_stS M _, (M.stS_iff _ _).2 h⟩
    · jcases (key _ l (tb.numA_U1 i) hl').1 h with h | ⟨e, _⟩
      · exact h2 i (Nat.le_of_succ_le hi) l hl' h
      · jobtain e' := tb.numA_inj _ _ e
        exact absurd (e' ▸ hi) (Nat.not_succ_le_self _)

/-! ## A valuation is an assignment of bounds -/

/-- **Every transitive class that is a set and lies in the stage of a bound is the stage of a bound**, given by the
function `leafOf`. -/
structure Leaves (M : Ground S B) where
  leafOf : ∀ (C : SCls M.toBase) (b : B), (∀ z, C.P z → M.inSt b z) → (∃ x, ∀ z, M.mem z x ↔ C.P z) → B
  leafOf_iff : ∀ C b h h' z, M.inSt (leafOf C b h h') z ↔ C.P z

/-- The class of a valuation at a leaf is a set. -/
theorem stV_set {V : S} (hV : U1 M.toBase V) (i : Nat) : ∃ x, ∀ z, M.mem z x ↔ (stV M tb V i).P z := by
  obtain ⟨x, hx⟩ := M.sep' (.ex (.and (F.inR 3 2 0) (.and (F.tr 0) (.mem 1 0)))) [tb.numA i, V]
    (all_cons (tb.numA_U1 i) (all_cons hV all_nil))
  have h1 : ∀ z, M.mem z x ↔ U1 M.toBase z ∧ (stV M tb V i).P z := fun z =>
    (hx z).trans (and_congr Iff.rfl (jex_congr fun l _ =>
      and_congr (sat_inR M rfl rfl rfl) (and_congr (sat_tr M rfl) (SatR_mem_at rfl rfl))))
  refine ⟨x, fun z => ⟨fun h => ((h1 z).1 h).2, fun h => (h1 z).2 ⟨?_, h⟩⟩⟩
  have h : J (∃ l, U1 M.toBase l ∧ (InR M V (tb.numA i) l ∧ (Tr M l ∧ M.mem z l))) := h
  jobtain ⟨l, hl, _, _, hz⟩ := h
  exact hl.trans hz

/-- The class of a valuation at a leaf lies in the stage of the valuation. -/
theorem stV_inSt {V : S} {b : B} (hb : M.inSt b V) (i : Nat) (z : S) (h : (stV M tb V i).P z) : M.inSt b z := by
  have h : J (∃ l, U1 M.toBase l ∧ (InR M V (tb.numA i) l ∧ (Tr M l ∧ M.mem z l))) := h
  jobtain ⟨l, hl, hin, _, hz⟩ := h
  jobtain ⟨p, _, hk, hp⟩ := hin
  exact M.st_trans _ _ _ (kp_snd_inSt M hl hk (M.st_trans _ _ _ hb hp)) hz

/-- **Every valuation of `U1` is an assignment of bounds to the leaves**, under the modality. -/
theorem leaf_rep (lv : Leaves M) {V : S} (hV : U1 M.toBase V) :
    J (∃ bs : Nat → B, ∀ i, stV M tb V i = SCls.base M.toBase (bs i)) := by
  have hV' := hV
  jobtain ⟨b, hb⟩ := hV'
  exact ret ⟨fun i => lv.leafOf (stV M tb V i) b (stV_inSt M tb hb i) (stV_set M tb hV i), fun i =>
    SCls.ext' fun z => (lv.leafOf_iff _ _ _ _ z).symm⟩

/-! ## The names of the closed skeletons, and the valuation of an application -/

/-- **The names of the closed skeletons of every shape**, each with a bound `k` of its leaves. `LO` relates a
name to the leaves below its bound, `SH` relates a name and a leaf `i` to the leaf `i + k`. `NA` contains the
names of the leaves. -/
structure CNames (M : Ground S B) (tb : Tables M Nat) where
  cnum : ∀ σ : MSh, Nat → Sk Nat [] σ → S
  CODE : MSh → S
  LO : S
  SH : S
  NA : S
  cnum_U1 : ∀ σ k s, U1 M.toBase (cnum σ k s)
  CODE_U1 : ∀ σ, U1 M.toBase (CODE σ)
  LO_U1 : U1 M.toBase LO
  SH_U1 : U1 M.toBase SH
  NA_U1 : U1 M.toBase NA
  numA_NA : ∀ i, M.mem (tb.numA i) NA
  cnum_mem : ∀ σ k (s : Sk Nat [] σ), s.Lt k → M.mem (cnum σ k s) (CODE σ)
  code_iff : ∀ σ n, M.mem n (CODE σ) → J (∃ k s, s.Lt k ∧ n = cnum σ k s)
  cnum_k : ∀ σ k s σ' k' s', cnum σ k s = cnum σ' k' s' → J (k = k')
  cnum_inj : ∀ σ k s k' s', cnum σ k s = cnum σ k' s' → J (s = s')
  lo_iff : ∀ t, U1 M.toBase t → (M.mem t LO ↔ J (∃ σ k s i, i < k ∧ IsKp M t (cnum σ k s) (tb.numA i)))
  sh_iff : ∀ t, U1 M.toBase t → (M.mem t SH ↔
    J (∃ σ k s i pp, U1 M.toBase pp ∧ IsKp M pp (cnum σ k s) (tb.numA i) ∧ IsKp M t pp (tb.numA (i + k))))

/-- The pair of the pair of `a` and `b` and of `c` is a member of `R`. -/
def InR3 (R a b c : S) : Prop := J (∃ pp, U1 M.toBase pp ∧ (IsKp M pp a b ∧ InR M R pp c))

instance (R a b c : S) : Closed (InR3 M R a b c) := inferInstanceAs (Closed (J _))

def F.inR3 (R a b c : Nat) : Form := .ex (.and (F.kp 0 (a + 1) (b + 1)) (F.inR (R + 1) 0 (c + 1)))

theorem sat_inR3 {v : List S} {R a b c : Nat} {xR xa xb xc : S} (hR : v[R]? = some xR)
    (ha : v[a]? = some xa) (hb : v[b]? = some xb) (hc : v[c]? = some xc) :
    SatR (U1 M.toBase) M.mem Eq (F.inR3 R a b c) v ↔ InR3 M xR xa xb xc :=
  jex_congr fun pp _ => and_congr (sat_kp M (look_z pp v) (look_s pp ha) (look_s pp hb))
    (sat_inR M (look_s pp hR) (look_z pp v) (look_s pp hc))

variable (cn : CNames M tb)

namespace CNames

theorem dec_lo {n a : S} (hn : U1 M.toBase n) (ha : U1 M.toBase a) (h : InR M cn.LO n a) :
    J (∃ σ k s i, i < k ∧ n = cn.cnum σ k s ∧ a = tb.numA i) := by
  jobtain ⟨p, hp, hk, hm⟩ := h
  jobtain ⟨σ, k, s, i, hi, hk'⟩ := (cn.lo_iff p hp).1 hm
  obtain ⟨e1, e2⟩ := kp_inj M hn ha (cn.cnum_U1 σ k s) (tb.numA_U1 i) hk hk'
  exact ret ⟨σ, k, s, i, hi, e1, e2⟩

theorem enc_lo (σ : MSh) (k : Nat) (s : Sk Nat [] σ) {i : Nat} (hi : i < k) :
    InR M cn.LO (cn.cnum σ k s) (tb.numA i) := by
  obtain ⟨p, hp, hk⟩ := exists_kp M (cn.cnum_U1 σ k s) (tb.numA_U1 i)
  exact ret ⟨p, hp, hk, (cn.lo_iff p hp).2 (ret ⟨σ, k, s, i, hi, hk⟩)⟩

theorem dec_sh {n a a' : S} (hn : U1 M.toBase n) (ha : U1 M.toBase a) (ha' : U1 M.toBase a')
    (h : InR3 M cn.SH n a a') :
    J (∃ σ k s i, n = cn.cnum σ k s ∧ a = tb.numA i ∧ a' = tb.numA (i + k)) := by
  jobtain ⟨pp, hpp, hk, h⟩ := h
  jobtain ⟨p, hp, hk2, hm⟩ := h
  jobtain ⟨σ, k, s, i, pp', hpp', hk', hk2'⟩ := (cn.sh_iff p hp).1 hm
  obtain ⟨e1, e2⟩ := kp_inj M hpp ha' hpp' (tb.numA_U1 _) hk2 hk2'
  rw [e1] at hk
  obtain ⟨e3, e4⟩ := kp_inj M hn ha (cn.cnum_U1 σ k s) (tb.numA_U1 i) hk hk'
  exact ret ⟨σ, k, s, i, e3, e4, e2⟩

theorem enc_sh (σ : MSh) (k : Nat) (s : Sk Nat [] σ) (i : Nat) :
    InR3 M cn.SH (cn.cnum σ k s) (tb.numA i) (tb.numA (i + k)) := by
  obtain ⟨pp, hpp, hk⟩ := exists_kp M (cn.cnum_U1 σ k s) (tb.numA_U1 i)
  obtain ⟨p, hp, hk2⟩ := exists_kp M hpp (tb.numA_U1 (i + k))
  exact ret ⟨pp, hpp, hk, ret ⟨p, hp, hk2, (cn.sh_iff p hp).2 (ret ⟨σ, k, s, i, pp, hpp, hk, hk2⟩)⟩⟩

end CNames

/-- **`V''` is a valuation of an application**: it has the sets of `V` at the leaves below the bound `k` of `n`, and
at the leaf `i + k` the sets of `V'` at the leaf `i`. -/
def Merge (n V V' V'' : S) : Prop :=
  (∀ a, U1 M.toBase a → (InR M cn.LO n a → ∀ l, U1 M.toBase l → (InR M V'' a l ↔ InR M V a l))) ∧
  (∀ a, U1 M.toBase a → ∀ a', U1 M.toBase a' → (InR3 M cn.SH n a a' →
    ∀ l, U1 M.toBase l → (InR M V'' a' l ↔ InR M V' a l)))

instance (n V V' V'' : S) : Closed (Merge M tb cn n V V' V'') :=
  inferInstanceAs (Closed ((∀ a, U1 M.toBase a → (InR M cn.LO n a → ∀ l, U1 M.toBase l →
    (InR M V'' a l ↔ InR M V a l))) ∧ (∀ a, U1 M.toBase a → ∀ a', U1 M.toBase a' → (InR3 M cn.SH n a a' →
    ∀ l, U1 M.toBase l → (InR M V'' a' l ↔ InR M V' a l)))))

/-- The members of the valuation of an application. -/
def MI (n V V' p : S) : Prop :=
  J (∃ a', U1 M.toBase a' ∧ J (∃ l, U1 M.toBase l ∧ (IsKp M p a' l ∧
    J ((InR M cn.LO n a' ∧ InR M V a' l) ∨
      J (∃ a, U1 M.toBase a ∧ (InR3 M cn.SH n a a' ∧ InR M V' a l))))))

/-- The formula of `MI`, over the variables `p, n, V, V', LO, SH`. -/
def F.merge : Form :=
  .ex (.ex (.and (F.kp 2 1 0) (.or (.and (F.inR 6 3 1) (F.inR 4 1 0))
    (.ex (.and (F.inR3 8 4 0 2) (F.inR 6 0 1))))))

theorem sat_merge (p n V V' : S) (rest : List S) :
    SatR (U1 M.toBase) M.mem Eq F.merge (p :: n :: V :: V' :: cn.LO :: cn.SH :: rest) ↔ MI M tb cn n V V' p :=
  jex_congr fun _ _ => jex_congr fun _ _ => and_congr (sat_kp M rfl rfl rfl)
    ((SatR_or _ _ _).trans (J_congr (or_congr
      (and_congr (sat_inR M rfl rfl rfl) (sat_inR M rfl rfl rfl))
      (jex_congr fun _ _ => and_congr (sat_inR3 M rfl rfl rfl rfl) (sat_inR M rfl rfl rfl)))))

/-- **The valuation of an application exists in `U1`.** -/
theorem exists_merge {n V V' : S} (hn : U1 M.toBase n) (hV : U1 M.toBase V) (hV' : U1 M.toBase V') :
    ∃ V'', U1 M.toBase V'' ∧ Merge M tb cn n V V' V'' := by
  obtain ⟨W, hW0⟩ := M.sep' F.merge [n, V, V', cn.LO, cn.SH]
    (all_cons hn (all_cons hV (all_cons hV' (all_cons cn.LO_U1 (all_cons cn.SH_U1 all_nil)))))
  have hW : ∀ p, M.mem p W ↔ U1 M.toBase p ∧ MI M tb cn n V V' p := fun p =>
    (hW0 p).trans (and_congr Iff.rfl (sat_merge M tb cn p n V V' []))
  have hWU : U1 M.toBase W := by
    have hV1 := hV
    have hV1' := hV'
    jobtain ⟨bV, hbV⟩ := hV1
    jobtain ⟨bV', hbV'⟩ := hV1'
    jobtain ⟨bN, hbN⟩ := cn.NA_U1
    refine U1.of_sub (b := M.nxt (M.nxt (M.sup2 bN (M.sup2 bV bV')))) fun p hp => ?_
    obtain ⟨hpU, hp⟩ := (hW p).1 hp
    jobtain ⟨a', ha', hp⟩ := hp
    jobtain ⟨l, hl, hk, hor⟩ := hp
    refine kp_inSt M hpU hk ?_ ?_
    · -- the name of the leaf
      jcases hor with ⟨hlo, _⟩ | h
      · jobtain ⟨_, _, _, i, _, _, e⟩ := cn.dec_lo M tb hn ha' hlo
        exact e ▸ M.sup2_l _ _ _ (M.st_trans _ _ _ hbN (cn.numA_NA i))
      · jobtain ⟨a, ha, hsh, _⟩ := h
        jobtain ⟨_, k, _, i, _, _, e⟩ := cn.dec_sh M tb hn ha ha' hsh
        exact e ▸ M.sup2_l _ _ _ (M.st_trans _ _ _ hbN (cn.numA_NA (i + k)))
    · jcases hor with ⟨_, hin⟩ | h
      · jobtain ⟨p0, _, hk0, hp0⟩ := hin
        exact M.sup2_r _ _ _ (M.sup2_l _ _ _ (kp_snd_inSt M hl hk0 (M.st_trans _ _ _ hbV hp0)))
      · jobtain ⟨a, _, _, hin⟩ := h
        jobtain ⟨p0, _, hk0, hp0⟩ := hin
        exact M.sup2_r _ _ _ (M.sup2_r _ _ _ (kp_snd_inSt M hl hk0 (M.st_trans _ _ _ hbV' hp0)))
  -- the sets of `W` at a leaf
  have key : ∀ a' l, U1 M.toBase a' → U1 M.toBase l → (InR M W a' l ↔
      J ((InR M cn.LO n a' ∧ InR M V a' l) ∨
        J (∃ a, U1 M.toBase a ∧ (InR3 M cn.SH n a a' ∧ InR M V' a l)))) := by
    intro a' l ha' hl
    constructor
    · intro h
      jobtain ⟨p, hp, hk, hm⟩ := h
      jobtain ⟨a1, ha1, h⟩ := ((hW p).1 hm).2
      jobtain ⟨l1, hl1, hk1, hor⟩ := h
      obtain ⟨e1, e2⟩ := kp_inj M ha1 hl1 ha' hl hk1 hk
      rw [e1, e2] at hor
      exact hor
    · intro h
      obtain ⟨p, hp, hk⟩ := exists_kp M ha' hl
      exact ret ⟨p, hp, hk, (hW p).2 ⟨hp, ret ⟨a', ha', ret ⟨l, hl, hk, h⟩⟩⟩⟩
  refine ⟨W, hWU, fun a ha hlo l hl => (key a l ha hl).trans ⟨fun h => ?_, fun h => ret (Or.inl ⟨hlo, h⟩)⟩,
    fun a ha a' ha' hsh l hl => (key a' l ha' hl).trans ⟨fun h => ?_, fun h => ret (Or.inr (ret ⟨a, ha, hsh, h⟩))⟩⟩
  · jcases h with ⟨_, h⟩ | h
    · exact h
    · -- a leaf below the bound is not a shifted leaf
      jobtain ⟨a0, ha0, hsh, _⟩ := h
      jobtain ⟨σ, k, s, i, hi, e1, e2⟩ := cn.dec_lo M tb hn ha hlo
      jobtain ⟨σ', k', s', i', e1', _, e2'⟩ := cn.dec_sh M tb hn ha0 ha hsh
      jobtain ek := cn.cnum_k _ _ _ _ _ _ (e1.symm.trans e1')
      jobtain ei := tb.numA_inj _ _ (e2.symm.trans e2')
      rw [ei, ek] at hi
      exact absurd hi (Nat.not_lt.2 (Nat.le_add_left _ _))
  · jcases h with ⟨hlo, _⟩ | h
    · jobtain ⟨σ, k, s, i, hi, e1, e2⟩ := cn.dec_lo M tb hn ha' hlo
      jobtain ⟨σ', k', s', i', e1', _, e2'⟩ := cn.dec_sh M tb hn ha ha' hsh
      jobtain ek := cn.cnum_k _ _ _ _ _ _ (e1.symm.trans e1')
      jobtain ei := tb.numA_inj _ _ (e2.symm.trans e2')
      rw [ei, ek] at hi
      exact absurd hi (Nat.not_lt.2 (Nat.le_add_left _ _))
    · jobtain ⟨a0, ha0, hsh0, hin⟩ := h
      jobtain ⟨σ, k, s, i, e1, e2, e3⟩ := cn.dec_sh M tb hn ha0 ha' hsh0
      jobtain ⟨σ', k', s', i', e1', e2', e3'⟩ := cn.dec_sh M tb hn ha ha' hsh
      jobtain ek := cn.cnum_k _ _ _ _ _ _ (e1.symm.trans e1')
      jobtain ei := tb.numA_inj _ _ (e3.symm.trans e3')
      have e : i = i' := Nat.add_right_cancel (ek ▸ ei)
      rw [e2', ← e, ← e2]
      exact hin

end Constructive
