/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.CanonicalExtension

/-!
# The closed sieves form a sheaf

* `omegaClosed_sheaf`: two closed sieves that agree on a dense sieve are equal, and a compatible family of closed sieves over a
  cover glues to the closure of its union (Mac Lane and Moerdijk, *Sheaves in Geometry and Logic*, III.7).
* `omegaModel`: the level of propositions as a natural model.
* `omegaEqOver`: equality of the terms of any level of sheaves is a closed sieve: the sieve of the stages at which the two
  terms are related.
-/

set_option autoImplicit false

namespace SheafModel

universe v c

open Sheaf

variable {K : BasePreorder.{v}} [Topology K]

/-- A closed sieve that holds on a dense sieve below a stage `s` holds at `s`. -/
theorem closed_of_dense {p s : K.P} (X : (SetoidPresheaf.omegaClosed K).V p) (k : K.le s p) (S : Sieve K s)
    (hS : S.Dense) (H : ∀ (t : K.P) (k' : K.le t s), S.1 t k' → X.1.1 t (K.trans k' k)) :
    X.1.1 s k := by
  have h1 : (Topology.j (Sieve.res k X.1)).1 s (K.refl s) := Topology.mono S _ H s (K.refl s) hS
  exact X.2 s k ((Topology.j_res k (K.refl s) X.1).1 h1)

/-- Separation of `Ω_J`. -/
theorem omegaClosed_separated (p : K.P) (S : Sieve K p) (hS : S.Dense) (a b : (SetoidPresheaf.omegaClosed K).V p)
    (H : ∀ (q : K.P) (h : K.le q p), S.1 q h →
      (SetoidPresheaf.omegaClosed K).R (K.refl q) ((SetoidPresheaf.omegaClosed K).res h a) ((SetoidPresheaf.omegaClosed K).res h b)) :
    (SetoidPresheaf.omegaClosed K).R (K.refl p) a b := by
  have one : ∀ (x y : (SetoidPresheaf.omegaClosed K).V p),
      (∀ (q : K.P) (h : K.le q p), S.1 q h → ∀ (t : K.P) (k : K.le t q),
        x.1.1 t (K.trans k h) → y.1.1 t (K.trans k h)) →
      ∀ (s : K.P) (h' : K.le s p), x.1.1 s h' → y.1.1 s h' := by
    intro x y Hxy s h' hx
    refine closed_of_dense y h' (Sieve.res h' S) (hS.res h') ?_
    intro t k' ht
    exact Hxy t (K.trans k' h') ht t (K.refl t) (x.1.2 s t h' k' hx)
  intro s h'
  exact ⟨one a b (fun q h hq t k => (H q h hq t k).1) s h',
    one b a (fun q h hq t k => (H q h hq t k).2) s h'⟩

/-- The sieve of the stages where a member of the cover holds its value. -/
def omegaPre {p : K.P} (C : Cover K p) (x : (SetoidPresheaf.omegaClosed K).CoverFamily C)
    (hx : SetoidPresheaf.CoverFamily.Compat x) : Sieve K p :=
  ⟨fun q h => ∃ m : C.C q h, (x q h m).1.1 q (K.refl q),
    fun q s h h' hq => hq.elim fun m hm =>
      ⟨C.mono q s h h' m, ((hx q s h h' m (C.mono q s h h' m) s (K.refl s)).1
        ((x q h m).1.2 q s (K.refl q) h' hm))⟩⟩

/-- **The glued closed sieve**: the closure of `omegaPre`. -/
def omegaGlue {p : K.P} (C : Cover K p) (x : (SetoidPresheaf.omegaClosed K).CoverFamily C)
    (hx : SetoidPresheaf.CoverFamily.Compat x) : (SetoidPresheaf.omegaClosed K).V p :=
  ⟨Topology.j (omegaPre C x hx), fun q h hq => Topology.idem _ q h hq⟩

theorem omegaGlue_amalg {p : K.P} (C : Cover K p) (x : (SetoidPresheaf.omegaClosed K).CoverFamily C)
    (hx : SetoidPresheaf.CoverFamily.Compat x) (q : K.P) (h : K.le q p) (m : C.C q h) :
    (SetoidPresheaf.omegaClosed K).R h (omegaGlue C x hx) (x q h m) := by
  intro s k
  constructor
  · intro hs
    refine closed_of_dense (x q h m) k
      (Sieve.res (K.trans k h) (omegaPre C x hx)) ?_ ?_
    · exact (Topology.j_res (K.trans k h) (K.refl s) _).2 hs
    · intro t k' ht
      obtain ⟨m', hm'⟩ := ht
      exact ((hx q t h (K.trans k' k) m m' t (K.refl t))).2 hm'
  · intro hs
    refine Topology.unit _ s (K.trans k h) ⟨C.mono q s h k m, ?_⟩
    exact (hx q s h k m (C.mono q s h k m) s (K.refl s)).1 hs

/-- **`Ω_J` is a sheaf.** -/
def omegaClosed_sheaf : (SetoidPresheaf.omegaClosed K).IsSheaf where
  separated := omegaClosed_separated
  glue _ C x hx := omegaGlue C x hx
  glue_amalg _ C x hx q h m := omegaGlue_amalg C x hx q h m

/-- **The true closed sieves form a sheaf.** -/
def omegaTm_sheaf : (omegaTm K).IsSheaf where
  separated _ _ _ a b _ := omegaTm_irrel a b
  glue p C x hx := ⟨omegaGlue C (fun q h m => (x q h m).1) hx,
    Topology.mono C.sieve (omegaPre C (fun q h m => (x q h m).1) hx)
      (fun q h hq => hq.elim fun m => ⟨m, (x q h m).2⟩) p (K.refl p) C.sieve_dense⟩
  glue_amalg _ C x hx q h m := omegaGlue_amalg C (fun q h m => (x q h m).1) hx q h m

/-- **The level of propositions as a natural model**: `Ω_J` and its true sieves, with the
canonical context extension. -/
def omegaModel : NaturalModel.{v, v, c} K where
  Ty := SetoidPresheaf.omegaClosed K
  Tm := omegaTm K
  tp := omegaTp K
  ty_sheaf := omegaClosed_sheaf
  tm_sheaf := omegaTm_sheaf
  ext A := ContextExtension.canonical (omegaTp K) A

/-! ## Equality of the elements of a sheaf level, into `Ω_J` -/

section EqOver

universe w

variable {TyA TmA : SetoidPresheaf.{v, w} K} (tpA : SetoidPresheaf.Hom TmA TyA)

omit [Topology K] in
/-- Restriction along a composite is the composite of the restrictions, up to the relation. -/
theorem SetoidPresheaf.res_res (X : SetoidPresheaf.{v, w} K) {p q s : K.P} (h : K.le q p) (h' : K.le s q)
    (a : X.V p) : X.R (K.refl s) (X.res h' (X.res h a)) (X.res (K.trans h' h) a) :=
  X.R_func (X.R_trans (X.res_R h a) (X.res_R h' _)) (X.res_R (K.trans h' h) a)

/-- The sieve of the stages where two elements agree. -/
def eqSieve {p : K.P} (a b : TmA.V p) : Sieve K p :=
  ⟨fun q h => TmA.R (K.refl q) (TmA.res h a) (TmA.res h b), fun _ _ h h' e =>
    TmA.R_trans (TmA.R_trans (TmA.R_symm (SetoidPresheaf.res_res TmA h h' a))
      (SetoidPresheaf.R_func' TmA e (TmA.res_R h' _) (TmA.res_R h' _))) (SetoidPresheaf.res_res TmA h h' b)⟩

/-- Over a sheaf, the sieve of agreement is closed. -/
theorem eqSieve_closed (hTm : TmA.IsSheaf) {p : K.P} (a b : TmA.V p) (q : K.P) (h : K.le q p)
    (H : (Topology.j (eqSieve a b)).1 q h) : (eqSieve a b).1 q h := by
  refine hTm.separated q (Sieve.res h (eqSieve a b)) ((Topology.j_res h (K.refl q) _).2 H) _ _ ?_
  intro t k ht
  exact TmA.R_trans (TmA.R_trans (SetoidPresheaf.res_res TmA h k a) ht)
    (TmA.R_symm (SetoidPresheaf.res_res TmA h k b))

/-- Agreement as a closed sieve. -/
def eqΩ (hTm : TmA.IsSheaf) {p : K.P} (a b : TmA.V p) : (SetoidPresheaf.omegaClosed K).V p :=
  ⟨eqSieve a b, eqSieve_closed hTm a b⟩

theorem eqΩ_rel (hTm : TmA.IsSheaf) {p q : K.P} {h : K.le q p} {a b : TmA.V p}
    {a' b' : TmA.V q} (ea : TmA.R h a a') (eb : TmA.R h b b') :
    (SetoidPresheaf.omegaClosed K).R h (eqΩ hTm a b) (eqΩ hTm a' b') := by
  intro s h'
  have ra : TmA.R (K.refl s) (TmA.res (K.trans h' h) a) (TmA.res h' a') :=
    TmA.R_func (TmA.res_R _ a) (TmA.R_trans ea (TmA.res_R h' a'))
  have rb : TmA.R (K.refl s) (TmA.res (K.trans h' h) b) (TmA.res h' b') :=
    TmA.R_func (TmA.res_R _ b) (TmA.R_trans eb (TmA.res_R h' b'))
  exact ⟨fun e => TmA.R_trans (TmA.R_trans (TmA.R_symm ra) e) rb,
    fun e => TmA.R_trans (TmA.R_trans ra e) (TmA.R_symm rb)⟩

/-- **Equality of the elements of a sheaf level, as a closed sieve**: the stages where the two
elements agree (`EqStructure tpA omegaTp`). -/
def omegaEqOver (hTm : TmA.IsSheaf) : EqStructure tpA (omegaTp K) where
  Id _ a b _ _ := eqΩ hTm a b
  Id_R _ _ _ _ _ _ _ _ _ _ _ _ ea eb := eqΩ_rel hTm ea eb
  rfl {p} _ a _ := ⟨eqΩ hTm a a, TmA.R_refl p _⟩
  tp_rfl {p} _ _ _ := (SetoidPresheaf.omegaClosed K).R_refl p _
  reflect {p} _ a b _ _ e he := by
    have h1 : TmA.R (K.refl p) (TmA.res (K.refl p) a) (TmA.res (K.refl p) b) :=
      (he p (K.refl p)).1 e.2
    exact TmA.R_trans (TmA.R_trans (TmA.res_R _ a) h1) (TmA.R_symm (TmA.res_R _ b))
  Id_congr {p} _ a b _ _ e := fun s h' =>
    ⟨fun _ => SetoidPresheaf.R_func' TmA e (TmA.res_R h' a) (TmA.res_R h' b),
      fun _ => TmA.R_refl s _⟩
  irrel _ _ _ _ _ e e' _ _ := omegaTm_irrel e e'

end EqOver

end SheafModel
