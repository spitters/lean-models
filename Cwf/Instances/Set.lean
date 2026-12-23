/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Quot
import Cwf.Bool
import Cwf.Instances.Code

/-!
# The set model

`SetCwF.cwf` is the natural model on the category of types of `Type u` and functions: a type of
level `ℓ` over `Γ` is a family of codes `Γ → Code.U ℓ` (propositions at level `0`, types of
`Type u` above), a term is a family of pointed codes, context extension is the `Σ`-type. It has
all formers of the package except the universe tower (see `Cwf/Instances/Code.lean`).

Two instances of `Ω`:

* `omega`: `NoContent` holds of the types of level `0` only. It uses no choice.
* `omegaTotal`: `NoContent` holds of every type, so every subsingleton is classified. Its `classifyOut`
  produces an element of a subsingleton from the proposition that it is inhabited (unique
  choice), which in Lean needs `Classical.choice`.

Every other former is free of `Classical.choice`. Equations between functions and between
propositions use `Quot.sound` (`funext`) and `propext`.

Counterpart: M. Hofmann, *Syntax and semantics of dependent types*, §3 (the set-theoretic model).
-/

namespace Cwf

universe u

namespace SetCwF

open Cat Code

/-- **The set model**: families of types of `Type u`. -/
@[reducible] def cwf : CwF.{u + 1, u, u + 1} setCat.{u} where
  one := PUnit
  bang _ := fun _ => PUnit.unit
  bang_unique _ := rfl
  Ty ℓ Γ := Γ → U.{u} ℓ
  subTy σ A := fun δ => A (σ δ)
  subTy_id _ := rfl
  subTy_comp _ _ _ := rfl
  Tm ℓ Γ := Γ → Σ A : U.{u} ℓ, El A
  subTm σ t := fun δ => t (σ δ)
  subTm_id _ := rfl
  subTm_comp _ _ _ := rfl
  tp t := fun γ => (t γ).1
  tp_subTm _ _ := rfl
  ext Γ A := Σ γ : Γ, El (A γ)
  p _ := fun x => x.1
  q A := fun x => ⟨A x.1, x.2⟩
  tp_q _ := rfl
  pair σ a h := fun δ => ⟨σ δ, castEl (congrFun h δ) (a δ).2⟩
  p_pair _ _ _ := rfl
  q_pair _ a h := funext fun δ =>
    sigma_ext (congrFun h δ).symm (castEl_heq (congrFun h δ) (a δ).2)
  hom_ext _ _ h1 h2 := funext fun δ =>
    Sigma.ext (congrFun h1 δ) (sigma_snd (congrFun h2 δ))

/-! ## `Ω` -/

/-- Propositions that entail each other are equal. -/
theorem prop_ext' {Γ : Type u} (P Q : cwf.{u}.Ty 0 Γ) (f : cwf.{u}.Tm 0 (cwf.ext Γ P))
    (g : cwf.{u}.Tm 0 (cwf.ext Γ Q)) (hf : cwf.tp f = cwf.subTy (cwf.p P) Q)
    (hg : cwf.tp g = cwf.subTy (cwf.p Q) P) : P = Q :=
  funext fun γ => prop_ext (fun x => castEl (congrFun hf ⟨γ, x⟩) (f ⟨γ, x⟩).2)
    fun y => castEl (congrFun hg ⟨γ, y⟩) (g ⟨γ, y⟩).2

theorem prop_irrel' {Γ : Type u} (s t : cwf.{u}.Tm 0 Γ) (h : cwf.tp s = cwf.tp t) : s = t :=
  funext fun γ => sigma_ext (congrFun h γ)
    ((castEl_heq (congrFun h γ) (s γ).2).symm.trans (heq_of_eq (el_prop _ _)))

/-- The proposition of a type of level `0`: itself. -/
def toProp : {ℓ : Nat} → {Γ : Type u} → cwf.{u}.Ty ℓ Γ → ℓ = 0 → cwf.{u}.Ty 0 Γ
  | 0, _, A, _ => A
  | n + 1, _, _, h => absurd h (Nat.succ_ne_zero n)

/-- The two directions between a type of level `0` and its proposition. -/
def toPropIso : {ℓ : Nat} → {Γ : Type u} → (A : cwf.{u}.Ty ℓ Γ) → (h : ℓ = 0) → (γ : Γ) →
    Iso (El (toProp A h γ)) (El (A γ))
  | 0, _, _, _, _ => Iso.refl _
  | n + 1, _, _, h, _ => absurd h (Nat.succ_ne_zero n)

/-- **`Ω` without choice**: the types without computational content are those of level `0`. -/
def omega : cwf.{u}.OmegaF where
  prop_irrel := prop_irrel'
  NoContent {ℓ _} _ := ℓ = 0
  noContent_subTy _ _ h := h
  noContent_prop _ := rfl
  classify A _ h := toProp A h
  classifyIn A _ h := fun x => ⟨toProp A h x.1, (toPropIso A h x.1).inv x.2⟩
  tp_classifyIn _ _ _ := rfl
  classifyOut A _ h := fun x => ⟨A x.1, (toPropIso A h x.1).to x.2⟩
  tp_classifyOut _ _ _ := rfl
  prop_ext := prop_ext'

/-- **`Ω` with every subsingleton classified**, by the proposition that it is inhabited. -/
noncomputable def omegaTotal : cwf.{u}.OmegaF where
  prop_irrel := prop_irrel'
  NoContent _ := True
  noContent_subTy _ _ _ := trivial
  noContent_prop _ := trivial
  classify A _ _ := fun γ => prop (Nonempty (El (A γ)))
  classifyIn A _ _ := fun x => ⟨prop (Nonempty (El (A x.1))), prove ⟨x.2⟩⟩
  tp_classifyIn _ _ _ := rfl
  classifyOut A _ _ := fun x => ⟨A x.1, Classical.choice (holds x.2)⟩
  tp_classifyOut _ _ _ := rfl
  prop_ext := prop_ext'

instance : (omegaTotal.{u}).Total := ⟨fun _ => trivial⟩

/-! ## `Π`, at Lean's rule `imax` -/

/-- `Π`-types: dependent functions, at each point of the context. -/
def pi : cwf.{u}.PiF Level.imax where
  Pi A B := fun γ => Code.pi (A γ) fun x => B ⟨γ, x⟩
  subTy_Pi _ _ _ := rfl
  lam A b := fun γ =>
    ⟨Code.pi (A γ) (fun x => (b ⟨γ, x⟩).1), (piIso _ _).inv fun x => (b ⟨γ, x⟩).2⟩
  tp_lam _ _ := rfl
  subTm_lam _ _ _ := rfl
  unlam A B f h := fun x =>
    ⟨B x, (piIso (A x.1) (fun y => B ⟨x.1, y⟩)).to (castEl (congrFun h x.1) (f x.1).2) x.2⟩
  tp_unlam _ _ _ _ := rfl
  unlam_lam _ b _ := funext fun x =>
    sigma_ext rfl (heq_of_eq (congrFun ((piIso _ _).to_inv fun y => (b ⟨x.1, y⟩).2) x.2))
  lam_unlam A B f h := funext fun γ =>
    sigma_ext (congrFun h γ).symm
      ((heq_of_eq ((piIso (A γ) fun x => B ⟨γ, x⟩).inv_to (castEl (congrFun h γ) (f γ).2))).trans
        (castEl_heq (congrFun h γ) (f γ).2))

/-! ## `Σ`, identity types, `False`, `Bool` -/

/-- `Σ`-types: pairs, at each point of the context. -/
def sig : cwf.{u}.SigF where
  Sig A B := fun γ => Code.sig (A γ) fun x => B ⟨γ, x⟩
  subTy_Sig _ _ _ := rfl
  pr A B a ha b hb := fun γ =>
    ⟨Code.sig (A γ) (fun x => B ⟨γ, x⟩), (sigIso _ _).inv
      ⟨castEl (congrFun ha γ) (a γ).2, castEl (congrFun hb γ) (b γ).2⟩⟩
  tp_pr _ _ _ _ _ _ := rfl
  fst A B s hs := fun γ =>
    ⟨A γ, ((sigIso (A γ) fun x => B ⟨γ, x⟩).to (castEl (congrFun hs γ) (s γ).2)).1⟩
  tp_fst _ _ _ _ := rfl
  snd A B s hs := fun γ =>
    ⟨B ⟨γ, ((sigIso (A γ) fun x => B ⟨γ, x⟩).to (castEl (congrFun hs γ) (s γ).2)).1⟩,
      ((sigIso (A γ) fun x => B ⟨γ, x⟩).to (castEl (congrFun hs γ) (s γ).2)).2⟩
  tp_snd _ _ _ _ := rfl
  fst_pr A B a ha b hb _ := funext fun γ =>
    sigma_ext (congrFun ha γ).symm
      ((heq_of_eq (congrArg Sigma.fst ((sigIso (A γ) fun x => B ⟨γ, x⟩).to_inv _))).trans
        (castEl_heq (congrFun ha γ) _))
  snd_pr A B a ha b hb _ := funext fun γ => by
    have e := (sigIso (A γ) fun x => B ⟨γ, x⟩).to_inv
      ⟨castEl (congrFun ha γ) (a γ).2, castEl (congrFun hb γ) (b γ).2⟩
    refine (congrArg (fun z : Σ x : El (A γ), El (B ⟨γ, x⟩) =>
      (⟨B ⟨γ, z.1⟩, z.2⟩ : Σ X : U _, El X)) e).trans ?_
    exact sigma_ext (congrFun hb γ).symm (castEl_heq (congrFun hb γ) _)
  pr_fst_snd A B s hs := funext fun γ =>
    sigma_ext (congrFun hs γ).symm
      ((heq_of_eq ((sigIso (A γ) fun x => B ⟨γ, x⟩).inv_to _)).trans
        (castEl_heq (congrFun hs γ) _))
  subTm_fst _ _ _ _ _ _ := rfl
  subTm_snd _ _ _ _ _ _ := rfl

/-- Identity types: the equation of the two terms. -/
def id : cwf.{u}.ExtIdAll where
  Id _ a b := fun γ => prop (a γ = b γ)
  subTy_Id _ _ _ _ := rfl
  refl _ a := fun γ => ⟨prop (a γ = a γ), prove rfl⟩
  tp_refl _ _ _ := rfl
  eq_of_id _ _ _ e _ _ he := funext fun γ => holds (castEl (congrFun he γ) (e γ).2)

/-- A proof of `False` in the context, at a point. -/
theorem absurdAt {Γ : Type u} (e : cwf.{u}.Tm 0 Γ) (he : cwf.tp e = fun _ => prop False) (γ : Γ) :
    False :=
  holds (castEl (congrFun he γ) (e γ).2)

/-- `False`, with its large elimination. -/
def empty : cwf.{u}.EmptyF where
  Empty _ := fun _ => prop False
  subTy_Empty _ := rfl
  absurd _ e he := fun γ => (absurdAt e he γ).elim
  tp_absurd _ e he := funext fun γ => (absurdAt e he γ).elim
  absurd_unique _ e he _ _ := funext fun γ => (absurdAt e he γ).elim

/-- `Bool`, with its large elimination by cases. -/
def boolF : cwf.{u}.BoolF where
  B _ := fun _ => bool
  subTy_B _ := rfl
  tt _ := fun _ => ⟨bool, ULift.up true⟩
  tp_tt _ := rfl
  subTm_tt _ := rfl
  ff _ := fun _ => ⟨bool, ULift.up false⟩
  tp_ff _ := rfl
  subTm_ff _ := rfl
  elim P t f ht hf := fun x =>
    match x with
    | ⟨γ, ⟨true⟩⟩ => ⟨P ⟨γ, ULift.up true⟩, castEl (congrFun ht γ) (t γ).2⟩
    | ⟨γ, ⟨false⟩⟩ => ⟨P ⟨γ, ULift.up false⟩, castEl (congrFun hf γ) (f γ).2⟩
  tp_elim _ _ _ _ _ := funext fun x =>
    match x with
    | ⟨_, ⟨true⟩⟩ => rfl
    | ⟨_, ⟨false⟩⟩ => rfl
  elim_tt _ _ _ ht _ := funext fun γ =>
    sigma_ext (congrFun ht γ).symm (castEl_heq (congrFun ht γ) _)
  elim_ff _ _ _ _ hf := funext fun γ =>
    sigma_ext (congrFun hf γ).symm (castEl_heq (congrFun hf γ) _)
  elim_unique _ _ _ ht hf := funext fun x =>
    match x with
    | ⟨γ, ⟨true⟩⟩ => sigma_ext (congrFun ht γ) (castEl_heq (congrFun ht γ) _).symm
    | ⟨γ, ⟨false⟩⟩ => sigma_ext (congrFun hf γ) (castEl_heq (congrFun hf γ) _).symm

/-! ## Quotients -/

/-- The quotient at a point of the context. -/
abbrev quotAt {ℓ : Nat} {Γ : Type u} (A : cwf.{u}.Ty ℓ Γ) (R : cwf.{u}.Ty 0 (cwf.ext2 Γ A))
    (γ : Γ) : Iso (El (Code.quot (A γ) fun a b => R ⟨⟨γ, a⟩, b⟩))
      (Quot fun a b => Nonempty (El (R ⟨⟨γ, a⟩, b⟩))) :=
  quotIso (A γ) fun a b => R ⟨⟨γ, a⟩, b⟩

/-- Induction on the quotient at a point, into propositions. -/
def quotInd {X : Type u} {r : X → X → Prop} (P : Quot r → U.{u} 0)
    (h : ∀ x, El (P (Quot.mk r x))) (z : Quot r) : El (P z) :=
  prove (P := (P z).down) (Quot.ind (β := fun z => (P z).down) (fun x => (h x).down.down) z)

/-- Quotients: Lean's `Quot`, at each point of the context. -/
def quot : cwf.{u}.QuotF where
  Quot A R := fun γ => Code.quot (A γ) fun a b => R ⟨⟨γ, a⟩, b⟩
  subTy_Quot _ _ _ := rfl
  mkHom A R := fun x => ⟨x.1, (quotAt A R x.1).inv (Quot.mk _ x.2)⟩
  mkHom_p _ _ := rfl
  sound A R := funext fun z =>
    Sigma.ext rfl (heq_of_eq (congrArg (quotAt A R z.1.1.1).inv (Quot.sound ⟨z.2⟩)))
  lift A R X f hf hr := fun y =>
    ⟨X y.1, Quot.lift (fun a => castEl (congrFun hf ⟨y.1, a⟩) (f ⟨y.1, a⟩).2)
      (fun a b ⟨e⟩ => castEl_congr (congrFun hr ⟨⟨⟨y.1, a⟩, b⟩, e⟩) _ _)
      ((quotAt A R y.1).to y.2)⟩
  tp_lift _ _ _ _ _ _ := rfl
  lift_mk A R X f hf hr := funext fun x => by
    refine sigma_ext (congrFun hf x).symm ?_
    refine (heq_of_eq (congrArg (Quot.lift _ _) ((quotAt A R x.1).to_inv _))).trans ?_
    exact castEl_heq (congrFun hf x) _
  ind A R P h hh := fun y =>
    ⟨P y, castEl (congrArg (fun z => P ⟨y.1, z⟩) ((quotAt A R y.1).inv_to y.2))
      (quotInd (fun z => P ⟨y.1, (quotAt A R y.1).inv z⟩)
        (fun a => castEl (congrFun hh ⟨y.1, a⟩) (h ⟨y.1, a⟩).2) ((quotAt A R y.1).to y.2))⟩
  tp_ind _ _ _ _ _ := rfl
  mkHom_wk _ _ _ := rfl
  subTm_lift _ _ _ _ _ _ _ _ _ := rfl

end SetCwF

end Cwf
