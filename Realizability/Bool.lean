/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Realizability.NaturalModel
import Cwf.Bool

/-!
# The type of two elements

The assembly `boolAssembly P` has two elements. A realizer of `true` selects the first of two
arguments, and a realizer of `false` the second (`Selects`); these are Church's booleans. A combinator
branches on such a realizer (`branch`), and this tracks the elimination into every family (`boolF`).
-/

namespace Realizability

open Cwf ApplicativeStructure

universe u w

variable {A : ApplicativeStructure.{u}} (P : A.PCA)

/-- **The realizers of a boolean**: values that select their first (`true`) or second
(`false`) of two value arguments. -/
def Selects (b : Bool) (a : A.V) : Prop :=
  P.D a ∧ ∀ {x y : A.V}, P.D x → P.D y → ∃ c, A.app a x c ∧ A.app c y (if b then x else y)

theorem selects_true_k : Selects P true P.k := ⟨P.k_D, fun hx hy => P.k_app hx hy⟩

theorem selects_false_exists : ∃ a, Selects P false a := by
  obtain ⟨i, hiD, hi⟩ := P.ident
  obtain ⟨ka, hka, -⟩ := P.k_app hiD hiD
  refine ⟨ka, P.app_D P.k_D hiD hka, fun {x y} hx hy => ?_⟩
  obtain ⟨ka', hka', h2⟩ := P.k_app hiD hx
  cases P.det hka hka'
  exact ⟨i, h2, (hi hy).mpr rfl⟩

theorem selects_exists : ∀ b : Bool, ∃ a, Selects P b a
  | false => selects_false_exists P
  | true => ⟨P.k, selects_true_k P⟩

/-- **The assembly of two elements.** -/
def boolAssembly : Assembly.{u, w} P where
  X := ULift.{w} Bool
  R b a := Selects P b.down a
  total b := selects_exists P b.down
  val _ _ h := h.1

/-- **Branching on a boolean realizer**: for trackers `r₁`, `r₂` one value sends the pair of a
realizer `d` and a realizer of `b` to the value of `r₁ · d` (at `true`) or `r₂ · d`
(at `false`). -/
theorem branch {r₁ r₂ : A.V} (h₁ : P.D r₁) (h₂ : P.D r₂) : ∃ g, P.D g ∧
    ∀ {d e p v₁ v₂ : A.V} (b : Bool), P.D d → Selects P b e → P.PairOf d e p →
      A.app r₁ d v₁ → A.app r₂ d v₂ → A.app g p (if b then v₁ else v₂) := by
  obtain ⟨g, -, hgD, hg⟩ := P.abs_spec (n := 0)
    (.app (.app (P.sndExp (.var 0)) (.app (.const r₁) (P.fstExp (.var 0))))
      (.app (.const r₂) (P.fstExp (.var 0))))
    ⟨⟨⟨P.snd_D, trivial⟩, h₁, P.fst_D, trivial⟩, h₂, P.fst_D, trivial⟩ Fin.elim0
    (fun i => i.elim0)
  refine ⟨g, hgD, fun {d e p v₁ v₂} b hd he hp hv₁ hv₂ => ?_⟩
  have hpD : P.D p := P.pairOf_D hd he.1 hp
  obtain ⟨c, hc, hc'⟩ := he.2 (P.app_D h₁ hd hv₁) (P.app_D h₂ hd hv₂)
  refine (hg hpD).mpr ?_
  have hf : (P.fstExp (.var 0)).Ev (PCA.cons p Fin.elim0) d := P.ev_fst rfl (P.fst_pair hd he.1 hp)
  exact ⟨c, v₂, ⟨e, v₁, P.ev_snd rfl (P.snd_pair hd he.1 hp), ⟨r₁, d, rfl, hf, hv₁⟩, hc⟩,
    ⟨r₂, d, rfl, hf, hv₂⟩, hc'⟩

/-- `Bool` as a constant type of level `1`. -/
def boolTy (Γ : Assembly.{u, w} P) : (assemblyCwF P).Ty 1 Γ :=
  ⟨fun _ => boolAssembly P, fun h => absurd h Nat.one_ne_zero⟩

/-- A constant boolean is tracked (by `K` applied to one of its realizers). -/
theorem tracked_const_bool (Γ : Assembly.{u, w} P) (b : Bool) :
    Tracked Γ (fun _ => boolAssembly.{u, w} P) (fun _ => ⟨b⟩) := by
  obtain ⟨e, he⟩ := selects_exists P b
  obtain ⟨f, -, hfD, hf⟩ := P.k_const he.1
  exact ⟨f, hfD, fun γ a ha => ⟨e, (hf (Γ.val γ a ha)).mpr rfl, he⟩⟩

/-- The constant `b` of `Bool`. -/
def boolTm (b : Bool) (Γ : Assembly.{u, w} P) : (assemblyCwF P).Tm 1 Γ :=
  ⟨boolTy P Γ, fun _ => ⟨b⟩, tracked_const_bool P Γ b⟩

variable {P}

section Elim

variable {k : Nat} {Γ : Assembly.{u, w} P} (Pm : (assemblyCwF P).Ty k ((assemblyCwF P).ext Γ (boolTy P Γ)))
  (t f : (assemblyCwF P).Tm k Γ)
  (ht : (assemblyCwF P).tp t = (assemblyCwF P).subTy ((assemblyCwF P).sec (boolTm P true Γ) rfl) Pm)
  (hf : (assemblyCwF P).tp f = (assemblyCwF P).subTy ((assemblyCwF P).sec (boolTm P false Γ) rfl) Pm)

/-- The section of the elimination: `t` at `true`, `f` at `false`. -/
def boolElimSec : (z : ((assemblyCwF P).ext Γ (boolTy P Γ)).X) → (Pm.1 z).X
  | ⟨γ, ⟨true⟩⟩ => castCarrier ht γ (t.sec γ)
  | ⟨γ, ⟨false⟩⟩ => castCarrier hf γ (f.sec γ)

/-- The elimination is tracked (by `branch`). -/
theorem boolElim_tracked :
    Tracked ((assemblyCwF P).ext Γ (boolTy P Γ)) Pm.1 (boolElimSec Pm t f ht hf) := by
  obtain ⟨r₁, h₁, hr₁⟩ := t.tracked
  obtain ⟨r₂, h₂, hr₂⟩ := f.tracked
  obtain ⟨g, hgD, hg⟩ := branch P h₁ h₂
  refine ⟨g, hgD, ?_⟩
  rintro ⟨γ, ⟨b⟩⟩ p ⟨d, e, hd, he, hp⟩
  obtain ⟨v₁, hv₁, hv₁'⟩ := hr₁ γ d hd
  obtain ⟨v₂, hv₂, hv₂'⟩ := hr₂ γ d hd
  refine ⟨_, hg b (Γ.val γ d hd) he hp hv₁ hv₂, ?_⟩
  cases b with
  | false => exact (castCarrier_R hf γ _ _).mpr hv₂'
  | true => exact (castCarrier_R ht γ _ _).mpr hv₁'

end Elim

variable (P)

/-- **`Bool` in the natural model of families of assemblies.** -/
def boolF : (assemblyCwF.{u, w} P).BoolF where
  B Γ := boolTy P Γ
  subTy_B _ := rfl
  tt Γ := boolTm P true Γ
  tp_tt _ := rfl
  subTm_tt _ := rfl
  ff Γ := boolTm P false Γ
  tp_ff _ := rfl
  subTm_ff _ := rfl
  elim Pm t f ht hf := ⟨Pm, boolElimSec Pm t f ht hf, boolElim_tracked Pm t f ht hf⟩
  tp_elim _ _ _ _ _ := rfl
  elim_tt _ t _ ht _ := Tm.ext' ht.symm fun γ => castCarrier_heq ht γ (t.sec γ)
  elim_ff _ _ f _ hf := Tm.ext' hf.symm fun γ => castCarrier_heq hf γ (f.sec γ)
  elim_unique _ s hs ht hf := by
    refine Tm.ext' hs ?_
    rintro ⟨γ, ⟨b⟩⟩
    cases b with
    | false => exact (castCarrier_heq hf γ _).symm
    | true => exact (castCarrier_heq ht γ _).symm

end Realizability
