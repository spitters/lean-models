/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FragmentModel

/-!
# The recursors by gluing

An element of `ℕ` is a numeral only at the members of a cover. The successor, the recursor of `ℕ` and the case analysis of a sum are
defined at the members and glued.

* `FragmentModel.localSucc`, `FragmentModel.localNatRec`, `FragmentModel.localSumRec`, with their computation rules at the
  numerals and at the injections.
* `NatRecData`, `SumRecData`: the data of a recursion.

Eliminators by gluing are used in the sheaf models of T. Coquand, F. Ruch and C. Sattler, *Constructive sheaf models of type
theory* (2021).
-/

set_option autoImplicit false

namespace SheafModel


universe v w

open Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (M : FragmentModel.{v, w} Goal K n)

/-- The numeral `k` in the restriction of the code of `Nat` to a later stage. -/
def FragmentModel.numR {p q : K.P} (h : K.le q p) (k : Nat) :
    (M.C.S q).El (M.C.resU h (M.nat.natC p)) :=
  (M.C.S q).cast (((M.C.S q).codeEq_equiv 1).symm (M.nat.res_nat h)) (M.nat.natIn k)

theorem FragmentModel.numR_related {p q : K.P} (h : K.le q p) (k : Nat) :
    Related (M.C.S q) (M.numR h k) (M.nat.natIn k) :=
  Related.symm (Related.cast _ _)

/-- **The data of a recursion into a Kripke family over `Nat`**: a base case and a step at every
later stage, natural along restriction. -/
structure NatRecData {p : K.P} {l : Nat} (P : KripkeFamily M.C (M.nat.natC p) l) : Type (max v w) where
  /-- The base case. -/
  z : ∀ {q : K.P} (h : K.le q p), (M.C.S q).El (P.fam h (M.numR h 0))
  /-- The step. -/
  s : ∀ {q : K.P} (h : K.le q p) (k : Nat), (M.C.S q).El (P.fam h (M.numR h k)) →
    (M.C.S q).El (P.fam h (M.numR h (k + 1)))
  /-- The base case is natural. -/
  z_nat : ∀ {q t : K.P} (h : K.le q p) (h' : K.le t q),
    Related (M.C.S t) (M.C.resEl h' (z h)) (z (K.trans h' h))
  /-- The step is natural. -/
  s_nat : ∀ {q t : K.P} (h : K.le q p) (h' : K.le t q) (k : Nat)
    (y : (M.C.S q).El (P.fam h (M.numR h k))) (y' : (M.C.S t).El (P.fam (K.trans h' h) (M.numR _ k))),
    Related (M.C.S t) (M.C.resEl h' y) y' → Related (M.C.S t) (M.C.resEl h' (s h k y)) (s (K.trans h' h) k y')

namespace NatRecData

variable {M} {p : K.P} {l : Nat} {P : KripkeFamily M.C (M.nat.natC p) l} (d : NatRecData M P)

/-- The iterates at the numerals. -/
def iter {q : K.P} (h : K.le q p) (k : Nat) : (M.C.S q).El (P.fam h (M.numR h k)) :=
  Nat.rec (motive := fun k => (M.C.S q).El (P.fam h (M.numR h k))) (d.z h) (fun k y => d.s h k y) k

/-- **The iterates are natural along restriction.** -/
theorem iter_nat {q t : K.P} (h : K.le q p) (h' : K.le t q) (k : Nat) :
    Related (M.C.S t) (M.C.resEl h' (d.iter h k)) (d.iter (K.trans h' h) k) := by
  induction k with
  | zero => exact d.z_nat h h'
  | succ k ih => exact d.s_nat h h' k _ _ ih

/-- **Iterates at related numerals are related** (relative to `Goal`: equal numbers, or `Goal` and
the collapse of the core; `LocalCore.related_of_numeral`). -/
theorem iter_related {q : K.P} (h : K.le q p) {k k' : Nat}
    (e : (M.C.S q).Eqv _ (M.nat.natIn (p := q) k) (M.nat.natIn k')) :
    Related (M.C.S q) (d.iter h k) (d.iter h k') :=
  LocalCore.related_of_numeral M.toLocalCore P h (M.numR h) (M.numR_related h) (d.iter h) e

end NatRecData

variable {M}

/-- The code of the motive at a numeral to which an element is related, against the restriction
of the code of the motive at the element. -/
theorem FragmentModel.motive_code {p : K.P} {l : Nat} (P : KripkeFamily M.C (M.nat.natC p) l)
    (x : (M.C.S p).El (M.nat.natC p)) {q : K.P} (h : K.le q p) (k : Nat)
    (e : Related (M.C.S q) (M.C.resEl h x) (M.nat.natIn k)) :
    (M.C.S q).CodeEq (P.fam h (M.numR h k)) (M.C.resU h (P.at x)) := by
  refine ((M.C.S q).codeEq_equiv l).trans (P.resp_related h (K.trans h (K.refl p)) ?_)
    (((M.C.S q).codeEq_equiv l).symm (P.nat (K.refl p) h (atR M.C x)))
  exact Related.trans (M.numR_related h k) (Related.trans (Related.symm e) (Related.trans
    (M.C.resEl_related h (Related.cast _ _)) (Related.cast _ _)))

/-- Two numerals at which an element is at a stage and at a later stage are related. -/
theorem FragmentModel.num_eqv {p : K.P} (x : (M.C.S p).El (M.nat.natC p)) {q t : K.P} (h : K.le q p)
    (h' : K.le t q) {k k' : Nat} (e : Related (M.C.S q) (M.C.resEl h x) (M.nat.natIn k))
    (e' : Related (M.C.S t) (M.C.resEl (K.trans h' h) x) (M.nat.natIn k')) :
    (M.C.S t).Eqv _ (M.nat.natIn (p := t) k) (M.nat.natIn k') :=
  (Related.eqv (Related.trans (Related.symm (M.nat.res_natIn h' k)) (Related.trans
    (M.C.resEl_related h' (Related.symm e)) (Related.trans (M.C.resEl_trans_related h h' x) e'))))

/-- Under `Goal`, elements of equal codes are related (the collapse of the core). -/
theorem FragmentModel.related_of_goal {q : K.P} {ℓ : Nat} {X Y : (M.C.S q).U ℓ} (c : (M.C.S q).CodeEq X Y)
    (x : (M.C.S q).El X) (y : (M.C.S q).El Y) (a : Goal) : Related (M.C.S q) x y :=
  Related.trans (Related.cast c x) (Related.of_eqv (M.collapse _ _ a))

/-- The family of iterates over the cover of the local case analysis of an element. -/
def FragmentModel.natRecFamily {p : K.P} {l : Nat} {P : KripkeFamily M.C (M.nat.natC p) l} (d : NatRecData M P)
    (x : (M.C.S p).El (M.nat.natC p)) (q : K.P) (h : K.le q p)
    (m : M.cov.mem (M.natCase x).cov q h) : (M.C.S q).El (M.C.resU h (P.at x)) :=
  (M.C.S q).cast (M.motive_code P x h _ ((M.natCase x).num_spec q h m))
    (d.iter h ((M.natCase x).num q h m))

theorem FragmentModel.natRecFamily_compat {p : K.P} {l : Nat} {P : KripkeFamily M.C (M.nat.natC p) l}
    (d : NatRecData M P) (x : (M.C.S p).El (M.nat.natC p)) :
    CoverCompatible M.C M.cov (M.natCase x).cov (M.natRecFamily d x) := by
  intro q t h h' m m'
  have ek := M.num_eqv x h h' ((M.natCase x).num_spec q h m) ((M.natCase x).num_spec t _ m')
  exact Related.trans (M.C.resEl_related h' (Related.symm (Related.cast _ _))) (Related.trans (d.iter_nat h h' _)
    (Related.trans (d.iter_related _ ek) (Related.cast _ _)))

/-- **The recursor of `Nat` into a Kripke family, by gluing.** -/
def FragmentModel.localNatRec {p : K.P} {l : Nat} {P : KripkeFamily M.C (M.nat.natC p) l} (d : NatRecData M P)
    (x : (M.C.S p).El (M.nat.natC p)) : (M.C.S p).El (P.at x) :=
  M.glue.glue (M.natCase x).cov (M.natRecFamily d x) (M.natRecFamily_compat d x)

/-- **The glued value restricts to the iterate at the numeral of every member.** -/
theorem FragmentModel.localNatRec_mem {p : K.P} {l : Nat} {P : KripkeFamily M.C (M.nat.natC p) l}
    (d : NatRecData M P) (x : (M.C.S p).El (M.nat.natC p)) (q : K.P) (h : K.le q p)
    (m : M.cov.mem (M.natCase x).cov q h) :
    Related (M.C.S q) (M.C.resEl h (M.localNatRec d x)) (d.iter h ((M.natCase x).num q h m)) :=
  Related.trans (Related.of_eqv (M.glue.glue_amalg _ _ (M.natRecFamily_compat d x) q h m))
    (Related.symm (Related.cast _ _))

/-- **The computation rule at the numerals**: the recursor at the numeral `k` is the `k`-th
iterate. -/
theorem FragmentModel.localNatRec_num {p : K.P} {l : Nat} {P : KripkeFamily M.C (M.nat.natC p) l}
    (d : NatRecData M P) (k : Nat) :
    Related (M.C.S p) (M.localNatRec d (M.nat.natIn k)) (d.iter (K.refl p) k) := by
  have c : (M.C.S p).CodeEq (P.fam (K.refl p) (M.numR (K.refl p) k)) (P.at (M.nat.natIn k)) :=
    P.resp_related _ _ (Related.trans (M.numR_related _ k) (Related.cast _ _))
  refine Related.trans ?_ (Related.symm (Related.cast c _))
  refine Related.of_eqv (M.separated _ (M.cov.dense (M.natCase (M.nat.natIn k)).cov) _ _ ?_)
  intro q h hm
  refine hm.elim fun m => ?_
  have ek := Related.eqv (Related.trans (Related.symm ((M.natCase (M.nat.natIn k)).num_spec q h m))
      (M.nat.res_natIn h k))
  exact Related.eqv (Related.trans (M.localNatRec_mem d _ q h m) (Related.trans (d.iter_related h ek)
    (Related.trans (Related.symm (d.iter_nat (K.refl p) h k)) (M.C.resEl_related h (Related.cast c _)))))

/-- **The recursor respects the relation of `Nat`.** -/
theorem FragmentModel.localNatRec_resp {p : K.P} {l : Nat} {P : KripkeFamily M.C (M.nat.natC p) l}
    (d : NatRecData M P) {x y : (M.C.S p).El (M.nat.natC p)} (e : (M.C.S p).Eqv _ x y) :
    Related (M.C.S p) (M.localNatRec d x) (M.localNatRec d y) := by
  have c : (M.C.S p).CodeEq (P.at x) (P.at y) := P.resp _ ((M.C.S p).cast_eqv _ e)
  refine Related.trans (Related.cast c _) ?_
  refine Related.of_eqv (M.separated _ (M.top.meet _ _ p (K.refl p) (M.cov.dense (M.natCase x).cov)
    (M.cov.dense (M.natCase y).cov)) _ _ ?_)
  intro q h ⟨hx, hy⟩
  refine hx.elim fun mx => hy.elim fun my => ?_
  have ek := Related.eqv (Related.trans (Related.symm ((M.natCase x).num_spec q h mx))
      (Related.trans (M.C.resEl_related h (Related.of_eqv e)) ((M.natCase y).num_spec q h my)))
  exact Related.eqv (Related.trans (M.C.resEl_related h (Related.symm (Related.cast c _))) (Related.trans
    (M.localNatRec_mem d x q h mx) (Related.trans (d.iter_related h ek) (Related.symm (M.localNatRec_mem d y q h my)))))

/-- **The local computation rule**: at a later stage where the element is the numeral `k`, the
restriction of the recursor is the `k`-th iterate. -/
theorem FragmentModel.localNatRec_at {p : K.P} {l : Nat} {P : KripkeFamily M.C (M.nat.natC p) l} (d : NatRecData M P)
    (x : (M.C.S p).El (M.nat.natC p)) {q : K.P} (h : K.le q p) (k : Nat)
    (e : Related (M.C.S q) (M.C.resEl h x) (M.nat.natIn k)) :
    Related (M.C.S q) (M.C.resEl h (M.localNatRec d x)) (d.iter h k) := by
  have c := M.motive_code P x h k e
  refine Related.trans ?_ (Related.symm (Related.cast c _))
  refine Related.of_eqv (M.separated _ (@Sieve.Dense.res K M.top p q _ (M.cov.dense (M.natCase x).cov) h)
    _ _ ?_)
  intro t ht hm
  refine hm.elim fun m => ?_
  have ek := M.num_eqv x h ht e ((M.natCase x).num_spec t _ m)
  exact Related.eqv (Related.trans (M.C.resEl_trans_related h ht _) (Related.trans (M.localNatRec_mem d x t _ m)
    (Related.trans (Related.symm (d.iter_related _ ek)) (Related.trans (Related.symm (d.iter_nat h ht k))
      (M.C.resEl_related ht (Related.cast c _))))))

/-! ## The successor by gluing -/

variable (M) in
/-- The data of the successor as a recursion into the constant family of `Nat`: the numeral
`k + 1` at the numeral `k`. -/
def FragmentModel.succData (p : K.P) :
    NatRecData M (constFamily M.C (M.nat.natC p) (M.nat.natC p)) where
  z h := M.numR h 1
  s h k _ := M.numR h (k + 2)
  z_nat h h' := Related.trans (M.C.resEl_related h' (M.numR_related h 1)) (Related.trans (M.nat.res_natIn h' 1)
    (Related.symm (M.numR_related _ 1)))
  s_nat h h' k _ _ _ := Related.trans (M.C.resEl_related h' (M.numR_related h (k + 2)))
    (Related.trans (M.nat.res_natIn h' (k + 2)) (Related.symm (M.numR_related _ (k + 2))))

theorem FragmentModel.succData_iter {p q : K.P} (h : K.le q p) (k : Nat) :
    Related (M.C.S q) ((M.succData p).iter h k) (M.nat.natIn (k + 1)) := by
  cases k with
  | zero => exact M.numR_related h 1
  | succ k => exact M.numR_related h (k + 2)

/-- **The successor of an element of `Nat`, by gluing.** -/
def FragmentModel.localSucc {p : K.P} (x : (M.C.S p).El (M.nat.natC p)) : (M.C.S p).El (M.nat.natC p) :=
  (M.C.S p).cast (M.C.resU_refl _) (M.localNatRec (M.succData p) x)

theorem FragmentModel.localSucc_related {p : K.P} (x : (M.C.S p).El (M.nat.natC p)) :
    Related (M.C.S p) (M.localSucc x) (M.localNatRec (M.succData p) x) :=
  Related.symm (Related.cast _ _)

/-- **The successor at a numeral.** -/
theorem FragmentModel.localSucc_num {p : K.P} (k : Nat) :
    (M.C.S p).Eqv _ (M.localSucc (M.nat.natIn (p := p) k)) (M.nat.natIn (k + 1)) :=
  Related.eqv (Related.trans (M.localSucc_related _) (Related.trans (M.localNatRec_num _ k) (M.succData_iter _ k)))

/-- **The successor respects the relation.** -/
theorem FragmentModel.localSucc_resp {p : K.P} {x y : (M.C.S p).El (M.nat.natC p)}
    (e : (M.C.S p).Eqv _ x y) : (M.C.S p).Eqv _ (M.localSucc x) (M.localSucc y) :=
  Related.eqv (Related.trans (M.localSucc_related x) (Related.trans (M.localNatRec_resp _ e) (Related.symm (M.localSucc_related y))))

/-- **The successor at a later stage where the element is a numeral.** -/
theorem FragmentModel.localSucc_at {p : K.P} (x : (M.C.S p).El (M.nat.natC p)) {q : K.P}
    (h : K.le q p) (k : Nat) (e : Related (M.C.S q) (M.C.resEl h x) (M.nat.natIn k)) :
    Related (M.C.S q) (M.C.resEl h (M.localSucc x)) (M.nat.natIn (k + 1)) :=
  Related.trans (M.C.resEl_related h (M.localSucc_related x)) (Related.trans (M.localNatRec_at _ x h k e)
    (M.succData_iter h k))

/-- **The successor is natural along restriction.** -/
theorem FragmentModel.localSucc_res {p : K.P} (x : (M.C.S p).El (M.nat.natC p)) {q : K.P}
    (h : K.le q p) : Related (M.C.S q) (M.C.resEl h (M.localSucc x))
      (M.localSucc ((M.C.S q).cast (M.nat.res_nat h) (M.C.resEl h x))) := by
  refine Related.trans (Related.cast (M.nat.res_nat h) _) (Related.of_eqv (M.separated _ (@Sieve.Dense.res K M.top p q _
    (M.cov.dense (M.natCase x).cov) h) _ _ ?_))
  intro t ht hm
  refine hm.elim fun m => ?_
  have sk := (M.natCase x).num_spec t (K.trans ht h) m
  have e' : Related (M.C.S t) (M.C.resEl ht ((M.C.S q).cast (M.nat.res_nat h) (M.C.resEl h x)))
      (M.nat.natIn ((M.natCase x).num t (K.trans ht h) m)) :=
    Related.trans (M.C.resEl_related ht (Related.symm (Related.cast _ _))) (Related.trans (M.C.resEl_trans_related h ht x) sk)
  exact Related.eqv (Related.trans (M.C.resEl_related ht (Related.symm (Related.cast _ _))) (Related.trans
    (M.C.resEl_trans_related h ht _) (Related.trans (M.localSucc_at x (K.trans ht h) _ sk)
      (Related.symm (M.localSucc_at _ ht _ e')))))

/-! ## Sums -/

section Sum

variable {p : K.P} {ℓ : Nat} {h₁ : 1 ≤ ℓ} {h : ℓ ≤ n} {A B : (M.C.S p).U ℓ}

variable (M) in
/-- The left injection into the restriction of a sum code. -/
def FragmentModel.inlR {p : K.P} {ℓ : Nat} {h₁ : 1 ≤ ℓ} {h : ℓ ≤ n} {A B : (M.C.S p).U ℓ} {q : K.P}
    (hq : K.le q p) (a : (M.C.S q).El (M.C.resU hq A)) :
    (M.C.S q).El (M.C.resU hq (M.sumCode h₁ h A B)) :=
  (M.C.S q).cast (((M.C.S q).codeEq_equiv ℓ).symm (M.res_sumCode hq h₁ h))
    (M.inlEl (h₁ := h₁) (h := h) (B := M.C.resU hq B) a)

variable (M) in
/-- The right injection into the restriction of a sum code. -/
def FragmentModel.inrR {p : K.P} {ℓ : Nat} {h₁ : 1 ≤ ℓ} {h : ℓ ≤ n} {A B : (M.C.S p).U ℓ} {q : K.P}
    (hq : K.le q p) (b : (M.C.S q).El (M.C.resU hq B)) :
    (M.C.S q).El (M.C.resU hq (M.sumCode h₁ h A B)) :=
  (M.C.S q).cast (((M.C.S q).codeEq_equiv ℓ).symm (M.res_sumCode hq h₁ h))
    (M.inrEl (h₁ := h₁) (h := h) (A := M.C.resU hq A) b)

variable (M) in
/-- **The data of a case analysis into a Kripke family over a sum**: the two branches at every
later stage, natural along restriction. -/
structure SumRecData {p : K.P} {ℓ : Nat} {h₁ : 1 ≤ ℓ} {h : ℓ ≤ n} {A B : (M.C.S p).U ℓ} {l : Nat}
    (P : KripkeFamily M.C (M.sumCode h₁ h A B) l) : Type (max v w) where
  /-- The left branch. -/
  f₁ : ∀ {q : K.P} (hq : K.le q p) (a : (M.C.S q).El (M.C.resU hq A)),
    (M.C.S q).El (P.fam hq (M.inlR hq a))
  /-- The right branch. -/
  f₂ : ∀ {q : K.P} (hq : K.le q p) (b : (M.C.S q).El (M.C.resU hq B)),
    (M.C.S q).El (P.fam hq (M.inrR hq b))
  /-- The left branch is natural. -/
  f₁_nat : ∀ {q t : K.P} (hq : K.le q p) (h' : K.le t q) (a : (M.C.S q).El (M.C.resU hq A))
    (a' : (M.C.S t).El (M.C.resU (K.trans h' hq) A)), Related (M.C.S t) (M.C.resEl h' a) a' →
    Related (M.C.S t) (M.C.resEl h' (f₁ hq a)) (f₁ (K.trans h' hq) a')
  /-- The right branch is natural. -/
  f₂_nat : ∀ {q t : K.P} (hq : K.le q p) (h' : K.le t q) (b : (M.C.S q).El (M.C.resU hq B))
    (b' : (M.C.S t).El (M.C.resU (K.trans h' hq) B)), Related (M.C.S t) (M.C.resEl h' b) b' →
    Related (M.C.S t) (M.C.resEl h' (f₂ hq b)) (f₂ (K.trans h' hq) b')

/-- The injected elements of an element of a sum at two members, the later one below the
earlier: the left ones are related. -/
theorem FragmentModel.inl_inl {s : (M.C.S p).El (M.sumCode h₁ h A B)} {q t : K.P} (hq : K.le q p)
    (h' : K.le t q) {a : (M.C.S q).El (M.C.resU hq A)} {a' : (M.C.S t).El (M.C.resU (K.trans h' hq) A)}
    (e : Related (M.C.S q) (M.C.resEl hq s) (M.inlEl (h₁ := h₁) (h := h) (B := M.C.resU hq B) a))
    (e' : Related (M.C.S t) (M.C.resEl (K.trans h' hq) s)
      (M.inlEl (h₁ := h₁) (h := h) (B := M.C.resU (K.trans h' hq) B) a')) :
    Related (M.C.S t) (M.C.resEl h' a) a' := by
  refine M.inlEl_inj h₁ h (M.C.resU_trans hq h' A) (M.C.resU_trans hq h' B) _ _ ?_
  exact Related.trans (Related.symm ⟨_, M.res_inlEl h' h₁ h a⟩) (Related.trans (Related.symm (M.C.resEl_related h' e))
    (Related.trans (M.C.resEl_trans_related hq h' s) e'))

theorem FragmentModel.inr_inr {s : (M.C.S p).El (M.sumCode h₁ h A B)} {q t : K.P} (hq : K.le q p)
    (h' : K.le t q) {b : (M.C.S q).El (M.C.resU hq B)} {b' : (M.C.S t).El (M.C.resU (K.trans h' hq) B)}
    (e : Related (M.C.S q) (M.C.resEl hq s) (M.inrEl (h₁ := h₁) (h := h) (A := M.C.resU hq A) b))
    (e' : Related (M.C.S t) (M.C.resEl (K.trans h' hq) s)
      (M.inrEl (h₁ := h₁) (h := h) (A := M.C.resU (K.trans h' hq) A) b')) :
    Related (M.C.S t) (M.C.resEl h' b) b' := by
  refine M.inrEl_inj h₁ h (M.C.resU_trans hq h' A) (M.C.resU_trans hq h' B) _ _ ?_
  exact Related.trans (Related.symm ⟨_, M.res_inrEl h' h₁ h b⟩) (Related.trans (Related.symm (M.C.resEl_related h' e))
    (Related.trans (M.C.resEl_trans_related hq h' s) e'))

theorem FragmentModel.inl_inr {s : (M.C.S p).El (M.sumCode h₁ h A B)} {q t : K.P} (hq : K.le q p)
    (h' : K.le t q) {a : (M.C.S q).El (M.C.resU hq A)} {b' : (M.C.S t).El (M.C.resU (K.trans h' hq) B)}
    (e : Related (M.C.S q) (M.C.resEl hq s) (M.inlEl (h₁ := h₁) (h := h) (B := M.C.resU hq B) a))
    (e' : Related (M.C.S t) (M.C.resEl (K.trans h' hq) s)
      (M.inrEl (h₁ := h₁) (h := h) (A := M.C.resU (K.trans h' hq) A) b')) : Goal :=
  M.inlEl_inrEl h₁ h (M.C.resU_trans hq h' A) (M.C.resU_trans hq h' B) _ _
    (Related.trans (Related.symm ⟨_, M.res_inlEl h' h₁ h a⟩) (Related.trans (Related.symm (M.C.resEl_related h' e))
      (Related.trans (M.C.resEl_trans_related hq h' s) e')))

theorem FragmentModel.inr_inl {s : (M.C.S p).El (M.sumCode h₁ h A B)} {q t : K.P} (hq : K.le q p)
    (h' : K.le t q) {b : (M.C.S q).El (M.C.resU hq B)} {a' : (M.C.S t).El (M.C.resU (K.trans h' hq) A)}
    (e : Related (M.C.S q) (M.C.resEl hq s) (M.inrEl (h₁ := h₁) (h := h) (A := M.C.resU hq A) b))
    (e' : Related (M.C.S t) (M.C.resEl (K.trans h' hq) s)
      (M.inlEl (h₁ := h₁) (h := h) (B := M.C.resU (K.trans h' hq) B) a')) : Goal :=
  M.inlEl_inrEl h₁ h (((M.C.S t).codeEq_equiv ℓ).symm (M.C.resU_trans hq h' A))
    (((M.C.S t).codeEq_equiv ℓ).symm (M.C.resU_trans hq h' B)) _ _
    (Related.trans (Related.symm e') (Related.trans (Related.symm (M.C.resEl_trans_related hq h' s))
      (Related.trans (M.C.resEl_related h' e) ⟨_, M.res_inrEl h' h₁ h (A := M.C.resU hq A) b⟩)))

/-- The code of the motive at an element to which the restriction of `s` is related, against the
restriction of the code of the motive at `s`. -/
theorem FragmentModel.motive_sum_code {l : Nat} (P : KripkeFamily M.C (M.sumCode h₁ h A B) l)
    (s : (M.C.S p).El (M.sumCode h₁ h A B)) {q : K.P} (hq : K.le q p)
    (u : (M.C.S q).El (M.C.resU hq (M.sumCode h₁ h A B))) (e : Related (M.C.S q) (M.C.resEl hq s) u) :
    (M.C.S q).CodeEq (P.fam hq u) (M.C.resU hq (P.at s)) :=
  ((M.C.S q).codeEq_equiv l).trans (P.resp_related hq (K.trans hq (K.refl p))
    (Related.trans (Related.symm e) (Related.trans (M.C.resEl_related hq (Related.cast _ _)) (Related.cast _ _))))
    (((M.C.S q).codeEq_equiv l).symm (P.nat (K.refl p) hq (atR M.C s)))

/-- The value of a case analysis at one member, from the case of the element there. -/
def FragmentModel.caseVal {l : Nat} {P : KripkeFamily M.C (M.sumCode h₁ h A B) l} (d : SumRecData M P)
    (s : (M.C.S p).El (M.sumCode h₁ h A B)) {q : K.P} (hq : K.le q p) :
    PSum {a : (M.C.S q).El (M.C.resU hq A) // Related (M.C.S q) (M.C.resEl hq s)
        (M.inlEl (h₁ := h₁) (h := h) (B := M.C.resU hq B) a)}
      {b : (M.C.S q).El (M.C.resU hq B) // Related (M.C.S q) (M.C.resEl hq s)
        (M.inrEl (h₁ := h₁) (h := h) (A := M.C.resU hq A) b)} →
    (M.C.S q).El (M.C.resU hq (P.at s))
  | .inl x => (M.C.S q).cast (M.motive_sum_code P s hq _ (Related.trans x.2 (Related.cast _ _)))
      (d.f₁ hq x.1)
  | .inr y => (M.C.S q).cast (M.motive_sum_code P s hq _ (Related.trans y.2 (Related.cast _ _)))
      (d.f₂ hq y.1)

theorem FragmentModel.caseVal_spec {l : Nat} {P : KripkeFamily M.C (M.sumCode h₁ h A B) l} (d : SumRecData M P)
    (s : (M.C.S p).El (M.sumCode h₁ h A B)) {q : K.P} (hq : K.le q p)
    (c : PSum {a : (M.C.S q).El (M.C.resU hq A) // Related (M.C.S q) (M.C.resEl hq s)
        (M.inlEl (h₁ := h₁) (h := h) (B := M.C.resU hq B) a)}
      {b : (M.C.S q).El (M.C.resU hq B) // Related (M.C.S q) (M.C.resEl hq s)
        (M.inrEl (h₁ := h₁) (h := h) (A := M.C.resU hq A) b)}) :
    (∃ x : {a : (M.C.S q).El (M.C.resU hq A) // Related (M.C.S q) (M.C.resEl hq s)
        (M.inlEl (h₁ := h₁) (h := h) (B := M.C.resU hq B) a)},
        Related (M.C.S q) (M.caseVal d s hq c) (d.f₁ hq x.1)) ∨
    (∃ y : {b : (M.C.S q).El (M.C.resU hq B) // Related (M.C.S q) (M.C.resEl hq s)
        (M.inrEl (h₁ := h₁) (h := h) (A := M.C.resU hq A) b)},
        Related (M.C.S q) (M.caseVal d s hq c) (d.f₂ hq y.1)) := by
  cases c with
  | inl x => exact Or.inl ⟨x, Related.symm (Related.cast _ _)⟩
  | inr y => exact Or.inr ⟨y, Related.symm (Related.cast _ _)⟩

/-- The family of the values of the branches over the cover of the local case analysis. -/
def FragmentModel.sumRecFamily {l : Nat} {P : KripkeFamily M.C (M.sumCode h₁ h A B) l} (d : SumRecData M P)
    (s : (M.C.S p).El (M.sumCode h₁ h A B)) (q : K.P) (hq : K.le q p)
    (m : M.cov.mem (M.sumCase s).1 q hq) : (M.C.S q).El (M.C.resU hq (P.at s)) :=
  M.caseVal d s hq ((M.sumCase s).2 q hq m)

theorem FragmentModel.sumRecFamily_compat {l : Nat} {P : KripkeFamily M.C (M.sumCode h₁ h A B) l}
    (d : SumRecData M P) (s : (M.C.S p).El (M.sumCode h₁ h A B)) :
    CoverCompatible M.C M.cov (M.sumCase s).1 (M.sumRecFamily d s) := by
  intro q t hq h' m m'
  rcases M.caseVal_spec d s hq ((M.sumCase s).2 q hq m) with ⟨x, hx⟩ | ⟨y, hy⟩ <;>
    rcases M.caseVal_spec d s (K.trans h' hq) ((M.sumCase s).2 t _ m') with ⟨x', hx'⟩ | ⟨y', hy'⟩
  · exact Related.trans (M.C.resEl_related h' hx) (Related.trans
      (d.f₁_nat hq h' _ _ (M.inl_inl hq h' x.2 x'.2)) (Related.symm hx'))
  · exact M.related_of_goal (M.C.resU_trans hq h' _) _ _ (M.inl_inr hq h' x.2 y'.2)
  · exact M.related_of_goal (M.C.resU_trans hq h' _) _ _ (M.inr_inl hq h' y.2 x'.2)
  · exact Related.trans (M.C.resEl_related h' hy) (Related.trans
      (d.f₂_nat hq h' _ _ (M.inr_inr hq h' y.2 y'.2)) (Related.symm hy'))

/-- **Case analysis on a sum into a Kripke family, by gluing.** -/
def FragmentModel.localSumRec {l : Nat} {P : KripkeFamily M.C (M.sumCode h₁ h A B) l} (d : SumRecData M P)
    (s : (M.C.S p).El (M.sumCode h₁ h A B)) : (M.C.S p).El (P.at s) :=
  M.glue.glue (M.sumCase s).1 (M.sumRecFamily d s) (M.sumRecFamily_compat d s)

theorem FragmentModel.localSumRec_mem {l : Nat} {P : KripkeFamily M.C (M.sumCode h₁ h A B) l} (d : SumRecData M P)
    (s : (M.C.S p).El (M.sumCode h₁ h A B)) (q : K.P) (hq : K.le q p)
    (m : M.cov.mem (M.sumCase s).1 q hq) :
    Related (M.C.S q) (M.C.resEl hq (M.localSumRec d s)) (M.caseVal d s hq ((M.sumCase s).2 q hq m)) :=
  Related.of_eqv (M.glue.glue_amalg _ _ (M.sumRecFamily_compat d s) q hq m)

/-- **`ι` for the left injection.** -/
theorem FragmentModel.localSumRec_inl {l : Nat} {P : KripkeFamily M.C (M.sumCode h₁ h A B) l} (d : SumRecData M P)
    (a : (M.C.S p).El A) :
    Related (M.C.S p) (M.localSumRec d (M.inlEl (h₁ := h₁) (h := h) (B := B) a))
      (d.f₁ (K.refl p) (atR M.C a)) := by
  have ra : Related (M.C.S p) (M.inlR (B := B) (h₁ := h₁) (h := h) (K.refl p) (atR M.C a))
      (atR M.C (M.inlEl (h₁ := h₁) (h := h) (B := B) a)) :=
    Related.trans (Related.symm (Related.cast _ _)) (Related.trans (M.inlEl_related h₁ h (M.C.resU_refl B) _ _
      (Related.symm (Related.cast _ a))) (Related.cast _ _))
  have c : (M.C.S p).CodeEq (P.fam (K.refl p) (M.inlR (K.refl p) (atR M.C a)))
      (P.at (M.inlEl (h₁ := h₁) (h := h) (B := B) a)) := P.resp_related _ _ ra
  refine Related.trans ?_ (Related.symm (Related.cast c _))
  refine Related.of_eqv (M.separated _ (M.cov.dense (M.sumCase (M.inlEl (h₁ := h₁) (h := h) (B := B) a)).1)
    _ _ ?_)
  intro q hq hm
  refine hm.elim fun m => ?_
  have e₀ : Related (M.C.S q) (M.C.resEl hq (M.inlEl (h₁ := h₁) (h := h) (B := B) a))
      (M.inlEl (h₁ := h₁) (h := h) (B := M.C.resU hq B) (M.C.resEl hq a)) :=
    ⟨_, M.res_inlEl hq h₁ h a⟩
  rcases M.caseVal_spec d _ hq ((M.sumCase (M.inlEl (h₁ := h₁) (h := h) (B := B) a)).2 q hq m)
    with ⟨x, hx⟩ | ⟨y, hy⟩
  · have ea : Related (M.C.S q) (M.C.resEl hq (atR M.C a)) x.1 :=
      Related.trans (M.C.resEl_related hq (Related.symm (Related.cast _ _)))
        (M.inlEl_inj h₁ h ((M.C.S q).codeEq_refl _) ((M.C.S q).codeEq_refl _) _ _
          (Related.trans (Related.symm e₀) x.2))
    exact Related.eqv (Related.trans (M.localSumRec_mem d _ q hq m) (Related.trans hx (Related.trans
      (Related.symm (d.f₁_nat (K.refl p) hq _ _ ea)) (M.C.resEl_related hq (Related.cast c _)))))
  · exact M.collapse _ _ (M.inlEl_inrEl h₁ h ((M.C.S q).codeEq_refl _) ((M.C.S q).codeEq_refl _)
      _ _ (Related.trans (Related.symm e₀) y.2))

/-- **`ι` for the right injection.** -/
theorem FragmentModel.localSumRec_inr {l : Nat} {P : KripkeFamily M.C (M.sumCode h₁ h A B) l} (d : SumRecData M P)
    (b : (M.C.S p).El B) :
    Related (M.C.S p) (M.localSumRec d (M.inrEl (h₁ := h₁) (h := h) (A := A) b))
      (d.f₂ (K.refl p) (atR M.C b)) := by
  have rb : Related (M.C.S p) (M.inrR (A := A) (h₁ := h₁) (h := h) (K.refl p) (atR M.C b))
      (atR M.C (M.inrEl (h₁ := h₁) (h := h) (A := A) b)) :=
    Related.trans (Related.symm (Related.cast _ _)) (Related.trans (M.inrEl_related h₁ h (M.C.resU_refl A) _ _
      (Related.symm (Related.cast _ b))) (Related.cast _ _))
  have c : (M.C.S p).CodeEq (P.fam (K.refl p) (M.inrR (K.refl p) (atR M.C b)))
      (P.at (M.inrEl (h₁ := h₁) (h := h) (A := A) b)) := P.resp_related _ _ rb
  refine Related.trans ?_ (Related.symm (Related.cast c _))
  refine Related.of_eqv (M.separated _ (M.cov.dense (M.sumCase (M.inrEl (h₁ := h₁) (h := h) (A := A) b)).1)
    _ _ ?_)
  intro q hq hm
  refine hm.elim fun m => ?_
  have e₀ : Related (M.C.S q) (M.C.resEl hq (M.inrEl (h₁ := h₁) (h := h) (A := A) b))
      (M.inrEl (h₁ := h₁) (h := h) (A := M.C.resU hq A) (M.C.resEl hq b)) :=
    ⟨_, M.res_inrEl hq h₁ h b⟩
  rcases M.caseVal_spec d _ hq ((M.sumCase (M.inrEl (h₁ := h₁) (h := h) (A := A) b)).2 q hq m)
    with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact M.collapse _ _ (M.inlEl_inrEl h₁ h ((M.C.S q).codeEq_refl _) ((M.C.S q).codeEq_refl _)
      _ _ (Related.trans (Related.symm x.2) e₀))
  · have eb : Related (M.C.S q) (M.C.resEl hq (atR M.C b)) y.1 :=
      Related.trans (M.C.resEl_related hq (Related.symm (Related.cast _ _)))
        (M.inrEl_inj h₁ h ((M.C.S q).codeEq_refl _) ((M.C.S q).codeEq_refl _) _ _
          (Related.trans (Related.symm e₀) y.2))
    exact Related.eqv (Related.trans (M.localSumRec_mem d _ q hq m) (Related.trans hy (Related.trans
      (Related.symm (d.f₂_nat (K.refl p) hq _ _ eb)) (M.C.resEl_related hq (Related.cast c _)))))

/-- **The local computation rule for the left injection**: at a later stage where the element is
`inl a`, the restriction of the case analysis is the left branch at `a`. -/
theorem FragmentModel.localSumRec_at_inl {l : Nat} {P : KripkeFamily M.C (M.sumCode h₁ h A B) l} (d : SumRecData M P)
    (s : (M.C.S p).El (M.sumCode h₁ h A B)) {q : K.P} (hq : K.le q p) (a : (M.C.S q).El (M.C.resU hq A))
    (e : Related (M.C.S q) (M.C.resEl hq s) (M.inlEl (h₁ := h₁) (h := h) (B := M.C.resU hq B) a)) :
    Related (M.C.S q) (M.C.resEl hq (M.localSumRec d s)) (d.f₁ hq a) := by
  have c := M.motive_sum_code P s hq (M.inlR hq a) (Related.trans e (Related.cast _ _))
  refine Related.trans ?_ (Related.symm (Related.cast c _))
  refine Related.of_eqv (M.separated _ (@Sieve.Dense.res K M.top p q _ (M.cov.dense (M.sumCase s).1) hq)
    _ _ ?_)
  intro t ht hm
  refine hm.elim fun m => ?_
  rcases M.caseVal_spec d s (K.trans ht hq) ((M.sumCase s).2 t _ m) with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact Related.eqv (Related.trans (M.C.resEl_trans_related hq ht _) (Related.trans (M.localSumRec_mem d s t _ m)
      (Related.trans hx (Related.trans (Related.symm (d.f₁_nat hq ht a _ (M.inl_inl hq ht e x.2)))
        (M.C.resEl_related ht (Related.cast c _))))))
  · exact M.collapse _ _ (M.inl_inr hq ht e y.2)

/-- **The local computation rule for the right injection.** -/
theorem FragmentModel.localSumRec_at_inr {l : Nat} {P : KripkeFamily M.C (M.sumCode h₁ h A B) l} (d : SumRecData M P)
    (s : (M.C.S p).El (M.sumCode h₁ h A B)) {q : K.P} (hq : K.le q p) (b : (M.C.S q).El (M.C.resU hq B))
    (e : Related (M.C.S q) (M.C.resEl hq s) (M.inrEl (h₁ := h₁) (h := h) (A := M.C.resU hq A) b)) :
    Related (M.C.S q) (M.C.resEl hq (M.localSumRec d s)) (d.f₂ hq b) := by
  have c := M.motive_sum_code P s hq (M.inrR hq b) (Related.trans e (Related.cast _ _))
  refine Related.trans ?_ (Related.symm (Related.cast c _))
  refine Related.of_eqv (M.separated _ (@Sieve.Dense.res K M.top p q _ (M.cov.dense (M.sumCase s).1) hq)
    _ _ ?_)
  intro t ht hm
  refine hm.elim fun m => ?_
  rcases M.caseVal_spec d s (K.trans ht hq) ((M.sumCase s).2 t _ m) with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact M.collapse _ _ (M.inr_inl hq ht e x.2)
  · exact Related.eqv (Related.trans (M.C.resEl_trans_related hq ht _) (Related.trans (M.localSumRec_mem d s t _ m)
      (Related.trans hy (Related.trans (Related.symm (d.f₂_nat hq ht b _ (M.inr_inr hq ht e y.2)))
        (M.C.resEl_related ht (Related.cast c _))))))

end Sum

end SheafModel
