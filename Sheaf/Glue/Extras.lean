/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.Formers
import Sheaf.Glue.UniverseLaws
import Sheaf.Glue.WRec
import Sheaf.Glue.SheafBase

/-!
# The universe of sheaves with gluing: a level with booleans and propositions, uniqueness of eliminators

Let `K` be a preorder with a topology. This file has five independent complements to the universe of sheaves with
gluing.

* `Level.boolOmega`: the level of the base family with the booleans and the propositions, and the level above it
  (`Level.boolOmega.next`). The universe of the next level contains the code of the booleans (`boolSec_el`), of the
  type of propositions (`omegaSec_el`), of the proofs of a proposition (`prfSec_el`) and of a sum of two codes
  (`sumSec_el`, `boolOmegaSum_el`).
* `Cd.qlift_ext`: the lifting of a map to the quotient is unique: a map of the elements of the quotient into a code
  that respects the relation, commutes with restriction and agrees with the given map on the classes is related to
  the lifting at every element.
* `Cd.ccase_ext`, `Cd.sumCase_ext`: the case analysis on a sum is unique, in the same sense.
* `univ_rel_eq`: two related elements of the universe have equal decodings, at every stage below
  (`univ_rel_iff`: this characterises the relation); so the cast sends the elements of one decoding to related
  elements of the other (`univ_rel_coe`).
* `Base.ofSheafCtx_r_iff`: for a separated type over a context, two elements over two points of the context whose
  chosen restrictions are joined by an edge are related exactly when their values at the stage are related along
  that edge; `Base.ofSheafCtx_r_iff_self`: over one point, along the identity edge.
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K]

/-! ## A level with booleans and propositions -/

section BoolOmegaLevel

variable (K) in
/-- The level of the base family with the booleans, the propositions and one more code. -/
def Level.boolOmega : Level.{v, u} K where
  Bs := Base.boolOmega.{v, u} (K := K)
  am := Base.Amalg.boolOmega.{v, u} (K := K)

variable (K) in
/-- The level above the level with the booleans and the propositions: its base codes are the universe of that level
and the codes of that universe. -/
def Level.boolOmega.next : Level.{v, max v u + 1} K :=
  (Level.boolOmega.{v, u} K).next

variable (p : K.P)

/-- The code of the booleans at every stage: a raw element of the universe. -/
def boolSec : USec (Base.boolOmega.{v, u} (K := K)) p :=
  fun s _ => ⟨_, boolc.{v, u} s, boolc_ok s⟩

/-- The code of the type of propositions at every stage: a raw element of the universe. -/
def omegaSec : USec (Base.boolOmega.{v, u} (K := K)) p :=
  fun s _ => ⟨_, omegac.{v, u} s, omegac_ok s⟩

/-- The code of the proofs of the restrictions of an element of the type of propositions: a raw element of the
universe. -/
def prfSec {P : OSec.{v, u} p} (hP : OEl P) : USec (Base.boolOmega.{v, u} (K := K)) p :=
  fun s k => ⟨_, Cd.prfO (Base.boolOmega.{v, u} (K := K)) (fun t kt => P t (K.trans kt k)),
    Cd.prfO_ok (OEl.mono hP s k)⟩

/-- The universe contains the code of the booleans. -/
theorem boolSec_el : Cd.el (univCode (Base.boolOmega.{v, u} (K := K)) p) p (K.refl p) (boolSec.{v, u} p) :=
  fun _ _ _ _ => Loc.unit fun _ _ => rfl

/-- The universe contains the code of the type of propositions. -/
theorem omegaSec_el : Cd.el (univCode (Base.boolOmega.{v, u} (K := K)) p) p (K.refl p) (omegaSec.{v, u} p) :=
  fun _ _ _ _ => trivial

/-- The universe contains the code of the proofs of an element of the type of propositions. -/
theorem prfSec_el {P : OSec.{v, u} p} (hP : OEl P) :
    Cd.el (univCode (Base.boolOmega.{v, u} (K := K)) p) p (K.refl p) (prfSec.{v, u} p hP) :=
  fun _ _ _ _ => ORel.refl _

/-- The code of the booleans has a code in the next level. -/
example : (elCode ⟨_, boolc.{v, u} p, boolc_ok p⟩).Ok := elCode_ok _

/-- The code of the type of propositions has a code in the next level. -/
example : (elCode ⟨_, omegac.{v, u} p, omegac_ok p⟩).Ok := elCode_ok _

/-- The code of the proofs of an element of the type of propositions has a code in the next level. -/
example {P : OSec.{v, u} p} (hP : OEl P) :
    (elCode ⟨_, Cd.prfO (Base.boolOmega.{v, u} (K := K)) P, Cd.prfO_ok hP⟩).Ok := elCode_ok _

end BoolOmegaLevel

section SumSec

variable {Bs₀ : Base.{v, u} K} [Base.Strict Bs₀] {p : K.P}
  {La La' : ∀ q, K.le q p → ∀ s, K.le s q → Type (max v u)}
  {a : ∀ q (h : K.le q p), Cd (CBase.{v, u} Cd.XB.{max v u} Bs₀) q (La q h)}
  {a' : ∀ q (h : K.le q p), Cd (CBase.{v, u} Cd.XB.{max v u} Bs₀) q (La' q h)}
  (oa : ∀ q h, Cd.Ok (a q h))
  (ca : ∀ q (h : K.le q p) s (k : K.le s q), Cd.eq (a q h) (a s (K.trans k h)) s k (K.refl s))
  (oa' : ∀ q h, Cd.Ok (a' q h))
  (ca' : ∀ q (h : K.le q p) s (k : K.le s q), Cd.eq (a' q h) (a' s (K.trans k h)) s k (K.refl s))

include oa ca oa' ca' in
/-- The restriction to a later stage of a family of two codes of the universe is such a family. -/
theorem two_res_good (s : K.P) (k : K.le s p) :
    (CFam.two (fun q (h : K.le q s) => a q (K.trans h k)) (fun q (h : K.le q s) => a' q (K.trans h k))).Good :=
  CFam.two_good (fun q h => oa q (K.trans h k)) (fun q h t kt => ca q (K.trans h k) t kt)
    (fun q h => oa' q (K.trans h k)) (fun q h t kt => ca' q (K.trans h k) t kt)

/-- The sum of two coherent families of codes of the universe at every stage: a raw element of the universe. -/
def sumSec : USec (CBase.{v, u} Cd.XB.{max v u} Bs₀) p :=
  fun s k => ⟨_, Cd.sumc (p := s) (fun q h => a q (K.trans h k)) (fun q h => a' q (K.trans h k)),
    Cd.sumc_ok (two_res_good oa ca oa' ca' s k)⟩

/-- The universe contains the sum of two of its elements. -/
theorem sumSec_el (S : Base.Amalg (CBase.{v, u} Cd.XB.{max v u} Bs₀)) :
    Cd.el (univCode (CBase.{v, u} Cd.XB.{max v u} Bs₀) p) p (K.refl p) (sumSec oa ca oa' ca') :=
  fun s k t kt => Cd.sumc_congr S (two_res_good oa ca oa' ca' s k) (two_res_good oa ca oa' ca' t (K.trans kt k))
    (fun u _ _ _ => Cd.ok_refl _ (oa u _) u (K.refl u)) (fun u _ _ _ => Cd.ok_refl _ (oa' u _) u (K.refl u))

end SumSec

section BoolOmegaSum

variable (p : K.P)

/-- The sum of the booleans and the propositions at every stage: a raw element of the universe of the level with the
booleans and the propositions. -/
def boolOmegaSum : USec (Base.boolOmega.{v, u} (K := K)) p :=
  sumSec (Bs₀ := Base.sum Base.omega.{v, u} Base.single.{v, u}) (p := p) (a := fun q _ => boolc.{v, u} q)
    (a' := fun q _ => omegac.{v, u} q) (fun q _ => boolc_ok q) (fun _ _ _ _ => Loc.unit fun _ _ => rfl)
    (fun q _ => omegac_ok q) (fun _ _ _ _ => trivial)

/-- The universe of the level with the booleans and the propositions contains their sum. -/
theorem boolOmegaSum_el :
    Cd.el (univCode (Base.boolOmega.{v, u} (K := K)) p) p (K.refl p) (boolOmegaSum.{v, u} p) :=
  sumSec_el _ _ _ _ Base.Amalg.boolOmega.{v, u}

/-- The sum of the booleans and the propositions has a code in the next level. -/
example : (elCode ⟨_, _, Cd.sumc_bool_omega_ok.{v, u} p⟩).Ok := elCode_ok _

/-- The elements of the universe of the level, as elements of the code of the universe in the next level. -/
example : Cd.el (univCode (Level.boolOmega.{v, u} K).Bs p) p (K.refl p) (boolSec.{v, u} p) := boolSec_el p

example : Cd.el (univCode (Level.boolOmega.{v, u} K).Bs p) p (K.refl p) (omegaSec.{v, u} p) := omegaSec_el p

example {P : OSec.{v, u} p} (hP : OEl P) :
    Cd.el (univCode (Level.boolOmega.{v, u} K).Bs p) p (K.refl p) (prfSec.{v, u} p hP) := prfSec_el p hP

example : Cd.el (univCode (Level.boolOmega.{v, u} K).Bs p) p (K.refl p) (boolOmegaSum.{v, u} p) :=
  boolOmegaSum_el p

/-- The code of the universe of the level is a code of the universe of the next level. -/
example : (univCode (Level.boolOmega.{v, u} K).Bs p).Ok := univCode_ok p

end BoolOmegaSum

namespace Cd

/-! ## Uniqueness of the lifting to the quotient -/

section QuotExt

variable {Bs : Base.{v, u} K} [Base.Strict Bs] {p : K.P} {L M : ∀ q, K.le q p → Type (max v u)}
  {D : ∀ q (h : K.le q p), Sec.{v, u} L q h → Prop}
  {R : ∀ q (h : K.le q p), Sec.{v, u} L q h → Sec.{v, u} L q h → Prop} {a : Cd Bs p L} {c : Cd Bs p M}
  (S : Base.Amalg Bs) (o : Ok (.quot D a R)) (oc : Ok c)
  (f : ∀ t (k : K.le t p) (x : Sec.{v, u} L t k), el a t k x → Sec.{v, u} M t k)
  (hf_el : ∀ t k x hx, el c t k (f t k x hx))
  (hf_rel : ∀ t k x y hx hy, rel a a t k k x y → rel c c t k k (f t k x hx) (f t k y hy))
  (hf_res : ∀ t k x hx u (ku : K.le u t), rel c c u (K.trans ku k) (K.trans ku k)
    (f u (K.trans ku k) (rs x ku) (el_mono a hx u ku)) (rs (f t k x hx) ku))
  (hf_R : ∀ t k x y hx hy, R t k x y → rel c c t k k (f t k x hx) (f t k y hy))
  (g : ∀ s (hs : K.le s p) (z : Sec.{v, u} (LE.{v, u} L) s hs), el (.quot D a R) s hs z → Sec.{v, u} M s hs)
  (g_rel : ∀ s hs z z' hz hz', rel (.quot D a R) (.quot D a R) s hs hs z z' →
    rel c c s hs hs (g s hs z hz) (g s hs z' hz'))
  (g_res : ∀ s hs z hz t (kt : K.le t s), rel c c t (K.trans kt hs) (K.trans kt hs) (rs (g s hs z hz) kt)
    (g t (K.trans kt hs) (rs z kt) (el_mono (.quot D a R) hz t kt)))
  (g_mk : ∀ s (hs : K.le s p) (x : Sec.{v, u} L s hs) (hx : el a s hs x),
    rel c c s hs hs (g s hs (qmk x) (qmk_el o hx)) (f s hs x hx))

include g_rel g_res g_mk in
/-- Uniqueness of the lifting to the quotient: a map of the elements of the quotient into the code that respects the
relation, commutes with restriction and agrees with the given map on the classes is related to the lifting at every
element. -/
theorem qlift_ext {q : K.P} {h : K.le q p} (z : Sec.{v, u} (LE.{v, u} L) q h) (hz : el (.quot D a R) q h z) :
    rel c c q h h (g q h z hz) (qlift S o oc f hf_el hf_rel hf_res hf_R z hz) := by
  have tr : ∀ {t : K.P} {k : K.le t p} {y₁ y₂ y₃ : Sec.{v, u} M t k}, rel c c t k k y₁ y₂ → rel c c t k k y₂ y₃ →
      rel c c t k k y₁ y₃ :=
    fun {t k _ _ _} r r' => rel_trans c c c (ok_refl c oc t k) (ok_refl c oc t k) r r'
  refine rel_loc c c q h h _ _ (Loc.mono (fun s k ⟨x, hx, r⟩ => ?_) (quot_locally_mk o hz))
  have hzs := el_mono (.quot D a R) hz s k
  exact tr (g_res q h z hz s k) (tr (g_rel _ _ _ _ hzs (qmk_el o hx) r) (tr (g_mk _ _ x hx)
    (tr (rel_symm c c (qlift_mk S o oc f hf_el hf_rel hf_res hf_R hx))
      (tr (rel_symm c c (qlift_rel S o oc f hf_el hf_rel hf_res hf_R hzs (qmk_el o hx) r))
        (rel_symm c c (qlift_res S o oc f hf_el hf_rel hf_res hf_R hz s k))))))

end QuotExt

/-! ## Uniqueness of the case analysis on a sum -/

section CaseExt

variable {ι : Type (max v u)} {X : ι → Type (max v u)} {Bs₀ : Base.{v, u} K} [Base.Strict Bs₀] {i : ι} {p : K.P}
  {F : CFam.{v, u} X Bs₀ i p} {Lc : ∀ q, K.le q p → Type (max v u)} {c : Cd (CBase.{v, u} X Bs₀) p Lc}
  (S : Base.Amalg (CBase.{v, u} X Bs₀)) (gd : F.Good) (oc : Ok c) (B : CCases F c)
  (φ : ∀ s (hs : K.le s p) (z : Sec.{v, u} F.sumL s hs), el (coprod F) s hs z → Sec.{v, u} Lc s hs)
  (φ_rel : ∀ s hs z z' hz hz', rel (coprod F) (coprod F) s hs hs z z' →
    rel c c s hs hs (φ s hs z hz) (φ s hs z' hz'))
  (φ_res : ∀ s hs z hz t (kt : K.le t s), rel c c t (K.trans kt hs) (K.trans kt hs) (rs (φ s hs z hz) kt)
    (φ t (K.trans kt hs) (rs z kt) (el_mono (coprod F) hz t kt)))
  (φ_inj : ∀ (b : X i) s (hs : K.le s p) (y : Sec.{v, u} (F.L b s hs) s (K.refl s))
    (hy : el (F.cd b s hs) s (K.refl s) y),
    rel c c s hs hs (φ s hs (inj S gd b hs y hy) (inj_el S gd hy)) (B.f b s hs y hy))

include φ_rel φ_res φ_inj in
/-- Uniqueness of the case analysis on the sum of a family: a map of the elements of the sum into the code that
respects the relation, commutes with restriction and satisfies the computation rule at the injections is related to
the case analysis at every element. -/
theorem ccase_ext {q : K.P} {h : K.le q p} (z : Sec.{v, u} F.sumL q h) (hz : el (coprod F) q h z) :
    rel c c q h h (φ q h z hz) (ccase S gd oc B z hz) := by
  have tr : ∀ {t : K.P} {k : K.le t p} {y₁ y₂ y₃ : Sec.{v, u} Lc t k}, rel c c t k k y₁ y₂ →
      rel c c t k k y₂ y₃ → rel c c t k k y₁ y₃ :=
    fun {t k _ _ _} r r' => rel_trans c c c (ok_refl c oc t k) (ok_refl c oc t k) r r'
  refine rel_loc c c q h h _ _ (Loc.mono (fun s k ⟨b, y₁, hy₁, r⟩ => ?_) (coprod_locally_inj S gd hz))
  have hzs := el_mono (coprod F) hz s k
  exact tr (φ_res q h z hz s k) (tr (φ_rel _ _ _ _ hzs (inj_el S gd hy₁) r) (tr (φ_inj b _ _ y₁ hy₁)
    (tr (rel_symm c c (ccase_inj S gd oc B b hy₁))
      (tr (rel_symm c c (ccase_rel S gd oc B hzs (inj_el S gd hy₁) r))
        (rel_symm c c (ccase_res S gd oc B hz s k))))))

end CaseExt

section SumCaseExt

variable {Bs₀ : Base.{v, u} K} [Base.Strict Bs₀] {p : K.P}
  {La La' : ∀ q, K.le q p → ∀ s, K.le s q → Type (max v u)}
  {a : ∀ q (h : K.le q p), Cd (CBase.{v, u} XB.{max v u} Bs₀) q (La q h)}
  {a' : ∀ q (h : K.le q p), Cd (CBase.{v, u} XB.{max v u} Bs₀) q (La' q h)}
  (S : Base.Amalg (CBase.{v, u} XB.{max v u} Bs₀)) (G : (CFam.two a a').Good)
  {Lc : ∀ q, K.le q p → Type (max v u)} {c : Cd (CBase.{v, u} XB.{max v u} Bs₀) p Lc} (oc : Ok c)
  (B : CCases (CFam.two a a') c)
  (φ : ∀ s (hs : K.le s p) (z : Sec.{v, u} (CFam.two a a').sumL s hs), el (sumc a a') s hs z → Sec.{v, u} Lc s hs)
  (φ_rel : ∀ s hs z z' hz hz', rel (sumc a a') (sumc a a') s hs hs z z' →
    rel c c s hs hs (φ s hs z hz) (φ s hs z' hz'))
  (φ_res : ∀ s hs z hz t (kt : K.le t s), rel c c t (K.trans kt hs) (K.trans kt hs) (rs (φ s hs z hz) kt)
    (φ t (K.trans kt hs) (rs z kt) (el_mono (sumc a a') hz t kt)))
  (φ_inl : ∀ s (hs : K.le s p) (y : Sec.{v, u} (La s hs) s (K.refl s)) (hy : el (a s hs) s (K.refl s) y),
    rel c c s hs hs (φ s hs (inl S G hs y hy) (inl_el S G hy)) (B.f ⟨true⟩ s hs y hy))
  (φ_inr : ∀ s (hs : K.le s p) (y : Sec.{v, u} (La' s hs) s (K.refl s)) (hy : el (a' s hs) s (K.refl s) y),
    rel c c s hs hs (φ s hs (inr S G hs y hy) (inr_el S G hy)) (B.f ⟨false⟩ s hs y hy))

include φ_rel φ_res φ_inl φ_inr in
/-- Uniqueness of the case analysis on the sum of two codes: a map of the elements of the sum into the code that
respects the relation, commutes with restriction and satisfies the two computation rules is related to the case
analysis at every element. -/
theorem sumCase_ext {q : K.P} {h : K.le q p} (z : Sec.{v, u} (CFam.two a a').sumL q h)
    (hz : el (sumc a a') q h z) : rel c c q h h (φ q h z hz) (sumCase S G oc B z hz) :=
  ccase_ext S G oc B φ φ_rel φ_res (fun b => match b with
    | ⟨true⟩ => φ_inl
    | ⟨false⟩ => φ_inr) z hz

end SumCaseExt

end Cd

/-! ## Related elements of the universe have equal decodings -/

section UnivEq

variable {Bs : Base.{v, u} K} [Base.Strict Bs] {p p' q : K.P} {h : K.le q p} {h' : K.le q p'} {x y : USec Bs q}

/-- Two related elements of the universe have equal decodings: the code of the first at a stage `w` and the code of
the second at a stage `w'` are equal at every stage below both. -/
theorem univ_rel_eq (hx : Cd.el (univCode Bs p) q h x) (hy : Cd.el (univCode Bs p') q h' y)
    (r : Cd.rel (univCode Bs p) (univCode Bs p') q h h' x y) {w w' u : K.P} (kw : K.le w q) (kw' : K.le w' q)
    (ku : K.le u w) (ku' : K.le u w') : Cd.eq (x w kw).code (y w' kw').code u ku ku' :=
  eq_of_coh (x := x) (x' := y) ku ku' (hx w kw) (hy w' kw')
    (Loc.mono (fun z _ H => (H z (K.refl z)).1) (Loc.res r u (K.trans ku kw)))

/-- Two elements of the universe are related exactly when their codes at every stage below are equal there. -/
theorem univ_rel_iff (hx : Cd.el (univCode Bs p) q h x) (hy : Cd.el (univCode Bs p') q h' y) :
    Cd.rel (univCode Bs p) (univCode Bs p') q h h' x y ↔
      ∀ s (k : K.le s q), Cd.eq (x s k).code (y s k).code s (K.refl s) (K.refl s) :=
  ⟨fun r s k => univ_rel_eq hx hy r k k (K.refl s) (K.refl s),
    fun H => Loc.unit fun s k t kt =>
      ⟨Cd.eq_trans _ _ _ (hx s k t kt) (H t (K.trans kt k)),
        Cd.eq_trans _ _ _ (H t (K.trans kt k)) (Cd.eq_symm _ _ (hy s k t kt))⟩⟩

/-- The elements of the decodings of two related elements of the universe correspond: the cast of an element of the
decoding of the first is an element of the decoding of the second, related to it. -/
theorem univ_rel_coe (S : Base.Amalg Bs) (hx : Cd.el (univCode Bs p) q h x) (hy : Cd.el (univCode Bs p') q h' y)
    (r : Cd.rel (univCode Bs p) (univCode Bs p') q h h' x y)
    {e : Sec.{v, u} (x q (K.refl q)).L q (K.refl q)} (he : Cd.el (x q (K.refl q)).code q (K.refl q) e) :
    Cd.el (y q (K.refl q)).code q (K.refl q)
        (Cd.coe S (x q (K.refl q)).ok (y q (K.refl q)).ok
          (univ_rel_eq hx hy r (K.refl q) (K.refl q) (K.refl q) (K.refl q)) e he) ∧
      Cd.rel (x q (K.refl q)).code (y q (K.refl q)).code q (K.refl q) (K.refl q) e
        (Cd.coe S (x q (K.refl q)).ok (y q (K.refl q)).ok
          (univ_rel_eq hx hy r (K.refl q) (K.refl q) (K.refl q) (K.refl q)) e he) :=
  ⟨Cd.coe_el S _ _ _ he, Cd.coe_rel S _ _ _ he⟩

end UnivEq

/-! ## The relation of the base family of a type over a context -/

section OverCtx

variable {K : BasePreorder.{v}} [Topology K] {Γ : Ctx K} {A : Ty Γ}

/-- For a separated type over a context, two elements over two points of the context whose chosen restrictions to the
stage are joined by an edge are related exactly when their values at the stage are related along that edge. -/
theorem Base.ofSheafCtx_r_iff (hs : A.Separated) {p p' : K.P} (γ : Γ.V p) (γ' : Γ.V p') (q : K.P) (h : K.le q p)
    (h' : K.le q p') (x : Sec.{v, v} ((Base.ofSheafCtx A).L γ) q h) (y : Sec.{v, v} ((Base.ofSheafCtx A).L γ') q h')
    (hx : Base.Strict.el (Bs := Base.ofSheafCtx A) γ q h x) (hy : Base.Strict.el (Bs := Base.ofSheafCtx A) γ' q h' y)
    (E : Γ.R (K.refl q) (Γ.res h γ) (Γ.res h' γ')) :
    (Base.ofSheafCtx A).r γ γ' q h h' x y ↔ A.R E (x q (K.refl q)) (y q (K.refl q)) := by
  constructor
  · intro H
    refine hs.R_of E (allSieve (crelAt A γ γ' h h' x y)) H.2 ?_
    intro b kb Sb γt e a' b' ha hb
    have F : Γ.R (K.refl b) (Γ.res (K.trans kb h) γ) (Γ.res (K.trans kb h') γ') :=
      Γ.R_func (resE Γ h kb (K.trans kb h) γ) (Γ.R_trans E (resE Γ h' kb (K.trans kb h') γ'))
    have P := (Sb b (K.refl b) b (K.refl b)).1 F
    have h1 := hx q (K.refl q) b kb (resE Γ _ kb _ γ)
    have h2 := hy q (K.refl q) b kb (resE Γ _ kb _ γ')
    exact A.R_trans (A.R_func ha h1) (A.R_trans P (A.R_func h2 hb))
  · intro H
    have c : ∀ t (kt : K.le t q) (F : Γ.R (K.refl t) (Γ.res (K.trans kt h) γ) (Γ.res (K.trans kt h') γ')),
        A.R F (x t kt) (y t kt) := fun t kt _ =>
      A.R_func (hx q (K.refl q) t kt (resE Γ _ kt _ γ)) (A.R_trans H (hy q (K.refl q) t kt (resE Γ _ kt _ γ')))
    refine ⟨Loc.unit fun s k => Γ.R_func (resE Γ h k (K.trans k h) γ)
      (Γ.R_trans E (resE Γ h' k (K.trans k h') γ')), Loc.unit fun s k t kt => ⟨fun F => ?_, fun F => ?_⟩⟩
    · exact A.R_trans (hx s k t kt (resE Γ _ kt _ γ)) (c t (K.trans kt k) (Γ.R_func (resE Γ _ kt _ γ) F))
    · exact A.R_trans (hy s k t kt (resE Γ _ kt _ γ'))
        (A.R_symm (c t (K.trans kt k) (Γ.R_symm (Γ.R_func (resE Γ _ kt _ γ') F))))

/-- For a separated type over a context, two elements over the same point of the context are related exactly when
their values at the stage are equal. -/
theorem Base.ofSheafCtx_r_iff_self (hs : A.Separated) {p : K.P} (γ : Γ.V p) (q : K.P) (h : K.le q p)
    (x y : Sec.{v, v} ((Base.ofSheafCtx A).L γ) q h) (hx : Base.Strict.el (Bs := Base.ofSheafCtx A) γ q h x)
    (hy : Base.Strict.el (Bs := Base.ofSheafCtx A) γ q h y) :
    (Base.ofSheafCtx A).r γ γ q h h x y ↔ A.R (Γ.R_refl q (Γ.res h γ)) (x q (K.refl q)) (y q (K.refl q)) :=
  Base.ofSheafCtx_r_iff hs γ γ q h h x y hx hy (Γ.R_refl q (Γ.res h γ))

end OverCtx

end Sheaf.Glue
