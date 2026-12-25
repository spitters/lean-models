/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Definable

/-!
# The well-order of `L W` and the choice operator `L.eps`

The order of names `Name.NLt` compares the stage, then the formula (by its Polish-notation code
`Form.enc : Form → List Nat` in the shortlex order), then the parameter lists in the shortlex
order of `Name.NLt` itself (a structural recursion). On well-formed names it is a well-order
(`Name.nlt_wf`, `Name.nlt_trans`, `Name.nlt_tri`; trichotomy is a statement about syntax and needs
no excluded middle). A set of `L W` is ordered by its least name (`L.IsLeastName`, which exists by
the hypothesis `em` and well-foundedness, and is unique by trichotomy): `L.lt`, a well-order under
`em` (`L.lt_wellOrder`). For `S : L W → Prop` with `∃ x, S x`, the least element is unique and the
hypothesis `uc` returns it: `L.eps`; `L.eps_mem`, `L.eps_least`, and `L.eps_ext` (the value depends
on the extension of `S` only).

Parameters are compared as names (in the order of names), not as sets in `L.lt` at earlier stages;
this avoids a second recursion over the stages. The two orders agree (`Constructible.NameOrder`). The
order is definable over the stages (`Constructible.WellOrder.OrderFormula`).

Counterpart: Gödel's well-order of `L` (Devlin, *Constructibility*, II.3: `<_L` by the least
stage, then the defining formula, then the parameters); Paulson's Isabelle/ZF `L` (the well-order
of `L` in `Constructible/AC_in_L.thy`); Park's staged sets for the stages.
-/

namespace Constructible.Hierarchy

universe u v

/-! ## Lexicographic and shortlex orders of lists -/

/-- The lexicographic order of lists: the first position where the two lists differ decides. A list and
a proper prefix of it are not comparable; in particular `[]` is neither below nor above any list. -/
def Lex {α : Type v} (r : α → α → Prop) : List α → List α → Prop
  | a :: as, b :: bs => r a b ∨ (a = b ∧ Lex r as bs)
  | [], _ => False
  | _ :: _, [] => False

/-- The shortlex order: by length, then lexicographically. -/
def SLex {α : Type v} (r : α → α → Prop) (l l' : List α) : Prop :=
  l.length < l'.length ∨ (l.length = l'.length ∧ Lex r l l')

section Lists

variable {α : Type v} (r : α → α → Prop)

theorem lex_nil_right (l : List α) : ¬ Lex r l [] := by
  cases l <;> simp [Lex]

theorem lex_cons_cons (a b : α) (as bs : List α) :
    Lex r (a :: as) (b :: bs) ↔ r a b ∨ (a = b ∧ Lex r as bs) := Iff.rfl

/-- Accessibility of the lexicographic order on lists of a fixed length whose elements satisfy
`P`, when the elements satisfying `P` are accessible. -/
theorem lex_acc (P : α → Prop) (hP : ∀ a, P a → Acc (fun x y => P x ∧ r x y) a) :
    ∀ n, ∀ l : List α, l.length = n → (∀ a ∈ l, P a) →
      Acc (fun l' l => (∀ a ∈ l', P a) ∧ l'.length = l.length ∧ Lex r l' l) l := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    cases l with
    | nil =>
      constructor
      intro l' ⟨_, _, h⟩
      exact absurd h (lex_nil_right r l')
    | cons _ _ => exact Nat.noConfusion hl
  | succ n ih =>
    intro l hl hPl
    cases l with
    | nil => exact Nat.noConfusion hl
    | cons a t =>
      have key : ∀ a, Acc (fun x y => P x ∧ r x y) a → P a → ∀ t : List α, t.length = n →
          (∀ b ∈ t, P b) →
          Acc (fun l' l => (∀ a ∈ l', P a) ∧ l'.length = l.length ∧ Lex r l' l) (a :: t) := by
        intro a hacc
        induction hacc with
        | intro a _ iha =>
          intro hPa t ht hPt
          have hAt := ih t ht hPt
          revert ht hPt
          induction hAt with
          | intro t _ iht =>
            intro ht hPt
            constructor
            intro l' ⟨hP', hlen, hlex⟩
            cases l' with
            | nil => exact Nat.noConfusion hlen
            | cons a' t' =>
              have hPa' : P a' := hP' a' List.mem_cons_self
              have hPt' : ∀ b ∈ t', P b := fun b hb => hP' b (List.mem_cons_of_mem _ hb)
              have hlen' : t'.length = t.length := Nat.succ.inj hlen
              rcases (lex_cons_cons r a' a t' t).1 hlex with h | ⟨rfl, h⟩
              · exact iha a' ⟨hPa', h⟩ hPa' t' (hlen'.trans ht) hPt'
              · exact iht t' ⟨hPt', hlen', h⟩ (hlen'.trans ht) hPt'
      exact key a (hP a (hPl a List.mem_cons_self)) (hPl a List.mem_cons_self) t
        (Nat.succ.inj hl) (fun b hb => hPl b (List.mem_cons_of_mem _ hb))

/-- Accessibility of the shortlex order on lists whose elements satisfy `P`. -/
theorem slex_acc (P : α → Prop) (hP : ∀ a, P a → Acc (fun x y => P x ∧ r x y) a) :
    ∀ l : List α, (∀ a ∈ l, P a) → Acc (fun l' l => (∀ a ∈ l', P a) ∧ SLex r l' l) l := by
  have main : ∀ n, ∀ l : List α, l.length = n → (∀ a ∈ l, P a) →
      Acc (fun l' l => (∀ a ∈ l', P a) ∧ SLex r l' l) l := by
    intro n
    induction n using wfInduction Nat.lt_wfRel.wf with
    | _ n ihn =>
      intro l hl hPl
      have hA := lex_acc r P hP n l hl hPl
      revert hl hPl
      induction hA with
      | intro l _ ihl =>
        intro hl hPl
        constructor
        intro l' ⟨hP', hs⟩
        rcases hs with hs | ⟨hlen, hlex⟩
        · exact ihn l'.length (hl ▸ hs) l' rfl hP'
        · exact ihl l' ⟨hP', hlen, hlex⟩ (hlen.trans hl) hP'
  intro l hl
  exact main l.length l rfl hl

theorem lex_trans : ∀ l1 l2 l3 : List α,
    (∀ x ∈ l1, ∀ y ∈ l2, ∀ z ∈ l3, r x y → r y z → r x z) →
    Lex r l1 l2 → Lex r l2 l3 → Lex r l1 l3 := by
  intro l1
  induction l1 with
  | nil => intro l2 l3 _ h; simp [Lex] at h
  | cons a as ih =>
    intro l2 l3 ht h12 h23
    cases l2 with
    | nil => simp [Lex] at h12
    | cons b bs =>
      cases l3 with
      | nil => simp [Lex] at h23
      | cons c cs =>
        rw [lex_cons_cons] at h12 h23 ⊢
        have tabc := ht a List.mem_cons_self b List.mem_cons_self c List.mem_cons_self
        rcases h12 with h12 | ⟨rfl, h12⟩ <;> rcases h23 with h23 | ⟨rfl, h23⟩
        · exact Or.inl (tabc h12 h23)
        · exact Or.inl h12
        · exact Or.inl h23
        · refine Or.inr ⟨rfl, ih bs cs ?_ h12 h23⟩
          intro x hx y hy z hz
          exact ht x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) z
            (List.mem_cons_of_mem _ hz)

theorem slex_trans (l1 l2 l3 : List α)
    (ht : ∀ x ∈ l1, ∀ y ∈ l2, ∀ z ∈ l3, r x y → r y z → r x z)
    (h12 : SLex r l1 l2) (h23 : SLex r l2 l3) : SLex r l1 l3 := by
  unfold SLex at *
  rcases h12 with h12 | ⟨e12, h12⟩ <;> rcases h23 with h23 | ⟨e23, h23⟩
  · exact Or.inl (Nat.lt_trans h12 h23)
  · exact Or.inl (e23 ▸ h12)
  · exact Or.inl (e12 ▸ h23)
  · exact Or.inr ⟨e12.trans e23, lex_trans r l1 l2 l3 ht h12 h23⟩

theorem lex_tri : ∀ l1 l2 : List α, l1.length = l2.length →
    (∀ x ∈ l1, ∀ y ∈ l2, r x y ∨ x = y ∨ r y x) →
    Lex r l1 l2 ∨ l1 = l2 ∨ Lex r l2 l1 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 hl _
    cases l2 with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Nat.noConfusion hl
  | cons a as ih =>
    intro l2 hl ht
    cases l2 with
    | nil => exact Nat.noConfusion hl
    | cons b bs =>
      rw [lex_cons_cons, lex_cons_cons]
      rcases ht a List.mem_cons_self b List.mem_cons_self with h | rfl | h
      · exact Or.inl (Or.inl h)
      · rcases ih bs (Nat.succ.inj hl) (fun x hx y hy =>
            ht x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) with h | rfl | h
        · exact Or.inl (Or.inr ⟨rfl, h⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
      · exact Or.inr (Or.inr (Or.inl h))

theorem slex_tri (l1 l2 : List α) (ht : ∀ x ∈ l1, ∀ y ∈ l2, r x y ∨ x = y ∨ r y x) :
    SLex r l1 l2 ∨ l1 = l2 ∨ SLex r l2 l1 := by
  unfold SLex
  rcases Nat.lt_trichotomy l1.length l2.length with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lex_tri r l1 l2 h ht with h' | h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h'⟩))
  · exact Or.inr (Or.inr (Or.inl h))

end Lists

/-- A minimal element of a nonempty predicate under a well-founded relation, by excluded
middle. -/
theorem exists_min {α : Type v} (em : ∀ p : Prop, p ∨ ¬ p) (r : α → α → Prop)
    (hwf : WellFounded r) (S : α → Prop) (h : ∃ a, S a) :
    ∃ a, S a ∧ ∀ b, S b → ¬ r b a := by
  rcases em (∃ a, S a ∧ ∀ b, S b → ¬ r b a) with h' | h'
  · exact h'
  · exfalso
    obtain ⟨a, ha⟩ := h
    have : ∀ a, ¬ S a := by
      intro a
      induction a using wfInduction hwf with
      | _ a ih =>
        intro hSa
        rcases em (∃ b, S b ∧ r b a) with ⟨b, hb, hba⟩ | hn
        · exact ih b hba hb
        · exact h' ⟨a, hSa, fun b hb hba => hn ⟨b, hb, hba⟩⟩
    exact this a ha

/-! ## The order of formulas -/

/-- The Polish-notation code of a formula. -/
def Form.enc : Form → List Nat
  | .mem i j => [0, i, j]
  | .eq i j => [1, i, j]
  | .neg φ => 2 :: φ.enc
  | .and φ ψ => 3 :: (φ.enc ++ ψ.enc)
  | .ex φ => 4 :: φ.enc

/-- Unique readability of the code. -/
theorem Form.enc_append_inj : ∀ (φ ψ : Form) (l l' : List Nat),
    φ.enc ++ l = ψ.enc ++ l' → φ = ψ ∧ l = l' := by
  intro φ
  induction φ with
  | mem i j =>
    intro ψ l l' h
    cases ψ <;> simp_all [Form.enc]
  | eq i j =>
    intro ψ l l' h
    cases ψ <;> simp_all [Form.enc]
  | neg φ ih =>
    intro ψ l l' h
    cases ψ with
    | neg ψ =>
      simp only [Form.enc, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih ψ l l' h
      exact ⟨rfl, rfl⟩
    | _ => simp [Form.enc] at h
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro ψ l l' h
    cases ψ with
    | and ψ₁ ψ₂ =>
      simp only [Form.enc, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h2⟩ := ih₁ ψ₁ _ _ h
      obtain ⟨rfl, rfl⟩ := ih₂ ψ₂ l l' h2
      exact ⟨rfl, rfl⟩
    | _ => simp [Form.enc] at h
  | ex φ ih =>
    intro ψ l l' h
    cases ψ with
    | ex ψ =>
      simp only [Form.enc, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih ψ l l' h
      exact ⟨rfl, rfl⟩
    | _ => simp [Form.enc] at h

theorem Form.enc_inj {φ ψ : Form} (h : φ.enc = ψ.enc) : φ = ψ :=
  (Form.enc_append_inj φ ψ [] [] (by simpa using h)).1

/-- The order of formulas: shortlex on the codes. -/
def Form.lt (φ ψ : Form) : Prop := SLex (· < ·) φ.enc ψ.enc

theorem Form.lt_acc (φ : Form) :
    Acc (fun φ' φ => (∀ a ∈ φ'.enc, True) ∧ SLex (· < ·) φ'.enc φ.enc) φ := by
  have h := slex_acc (α := Nat) (· < ·) (fun _ => True)
    (fun a _ => Subrelation.accessible (fun h => h.2) (Nat.lt_wfRel.wf.apply a)) φ.enc
    (fun _ _ => trivial)
  exact InvImage.accessible Form.enc h

theorem Form.lt_trans {φ ψ χ : Form} (h1 : Form.lt φ ψ) (h2 : Form.lt ψ χ) : Form.lt φ χ :=
  slex_trans _ _ _ _ (fun _ _ _ _ _ _ => Nat.lt_trans) h1 h2

theorem Form.lt_tri (φ ψ : Form) : Form.lt φ ψ ∨ φ = ψ ∨ Form.lt ψ φ := by
  rcases slex_tri (α := Nat) (· < ·) φ.enc ψ.enc (fun x _ y _ => Nat.lt_trichotomy x y) with
    h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (Form.enc_inj h))
  · exact Or.inr (Or.inr h)

/-! ## The order of names -/

namespace Name

variable {W : Type u} (o : WO W)

mutual
/-- The order of names: stage, then formula, then parameters (shortlex). -/
def NLt : Name W → Name W → Prop
  | node w φ ps, node w' φ' ps' =>
      o.lt w w' ∨ (w = w' ∧ (Form.lt φ φ' ∨ (φ = φ' ∧
        (ps.length < ps'.length ∨ (ps.length = ps'.length ∧ NLex ps ps')))))
/-- The lexicographic order of parameter lists. -/
def NLex : List (Name W) → List (Name W) → Prop
  | a :: as, b :: bs => NLt a b ∨ (a = b ∧ NLex as bs)
  | [], _ => False
  | _ :: _, [] => False
end

theorem nlex_iff : ∀ ps qs : List (Name W), NLex o ps qs ↔ Lex (NLt o) ps qs := by
  intro ps
  induction ps with
  | nil => intro qs; cases qs <;> simp [NLex, Lex]
  | cons p ps ih =>
    intro qs
    cases qs with
    | nil => simp [NLex, Lex]
    | cons q qs => simp only [NLex, Lex, ih]

theorem nlt_node {w w' : W} {φ φ' : Form} {ps ps' : List (Name W)} :
    NLt o (node w φ ps) (node w' φ' ps') ↔
      o.lt w w' ∨ (w = w' ∧ (Form.lt φ φ' ∨ (φ = φ' ∧ SLex (NLt o) ps ps'))) := by
  simp only [NLt, SLex, nlex_iff]

/-- The order of names restricted to well-formed names on the left. -/
def RelP (x y : Name W) : Prop := WF o x ∧ NLt o x y

theorem relP_acc : ∀ w : W, ∀ n : Name W, WF o n → n.stage = w → Acc (RelP o) n := by
  intro w
  induction w using wfInduction o.wf with
  | _ w ih =>
    intro n hn hw
    cases n with
    | node v φ ps =>
      simp only [stage] at hw
      subst hw
      let P : Name W → Prop := fun a => WF o a ∧ o.lt a.stage v
      have hP : ∀ a, P a → Acc (fun x y => P x ∧ NLt o x y) a := fun a ha =>
        Subrelation.accessible (fun h => ⟨h.1.1, h.2⟩) (ih a.stage ha.2 a ha.1 rfl)
      have hps : ∀ p ∈ ps, P p := fun p hp => ⟨((WF_node o).1 hn p hp).2, ((WF_node o).1 hn p hp).1⟩
      -- outer induction on the formula, inner on the parameters
      have key : ∀ φ, Acc (fun φ' φ => (∀ a ∈ φ'.enc, True) ∧ SLex (· < ·) φ'.enc φ.enc) φ →
          ∀ ps, (∀ p ∈ ps, P p) → Acc (RelP o) (node v φ ps) := by
        intro φ hφ
        induction hφ with
        | intro φ _ ihφ =>
          intro ps hps
          have hA := slex_acc (NLt o) P hP ps hps
          revert hps
          induction hA with
          | intro ps _ ihps =>
            intro hps
            constructor
            intro m ⟨hm, hlt⟩
            cases m with
            | node v' φ' ps' =>
              have hps' : ∀ p ∈ ps', o.lt p.stage v' ∧ WF o p := (WF_node o).1 hm
              rcases (nlt_node o).1 hlt with h | ⟨rfl, h | ⟨rfl, h⟩⟩
              · exact ih v' h _ hm rfl
              · exact ihφ φ' ⟨fun _ _ => trivial, h⟩ ps' fun p hp => ⟨(hps' p hp).2, (hps' p hp).1⟩
              · exact ihps ps' ⟨fun p hp => ⟨(hps' p hp).2, (hps' p hp).1⟩, h⟩
                  fun p hp => ⟨(hps' p hp).2, (hps' p hp).1⟩
      exact key φ (Form.lt_acc φ) ps hps

/-- **The order of well-formed names is well founded.** -/
theorem nlt_wf : WellFounded (fun a b : WName o => NLt o a.1 b.1) := by
  have conv : ∀ n, Acc (RelP o) n → ∀ h : WF o n,
      Acc (fun a b : WName o => NLt o a.1 b.1) ⟨n, h⟩ := by
    intro n hacc
    induction hacc with
    | intro n _ ihn =>
      intro h
      constructor
      intro ⟨m, hm⟩ hlt
      exact ihn m ⟨hm, hlt⟩ hm
  constructor
  intro ⟨n, h⟩
  exact conv n (relP_acc o _ n h rfl) h

/-- **Transitivity of the order of well-formed names.** -/
theorem nlt_trans : ∀ a b c : Name W, WF o a → WF o b → WF o c →
    NLt o a b → NLt o b c → NLt o a c := by
  intro a b c
  refine ind3 o (fun a b c => WF o a → WF o b → WF o c → NLt o a b → NLt o b c → NLt o a c)
    ?_ a b c
  intro a b c ih ha hb hc hab hbc
  cases a with
  | node v φ ps =>
    cases b with
    | node v' φ' ps' =>
      cases c with
      | node v'' φ'' ps'' =>
        rw [nlt_node] at hab hbc ⊢
        rcases hab with h1 | ⟨rfl, h1 | ⟨rfl, h1⟩⟩ <;>
          rcases hbc with h2 | ⟨rfl, h2 | ⟨rfl, h2⟩⟩
        · exact Or.inl (o.trans h1 h2)
        · exact Or.inl h1
        · exact Or.inl h1
        · exact Or.inl h2
        · exact Or.inr ⟨rfl, Or.inl (Form.lt_trans h1 h2)⟩
        · exact Or.inr ⟨rfl, Or.inl h1⟩
        · exact Or.inl h2
        · exact Or.inr ⟨rfl, Or.inl h2⟩
        · refine Or.inr ⟨rfl, Or.inr ⟨rfl, slex_trans _ _ _ _ ?_ h1 h2⟩⟩
          intro x hx y hy z hz
          have hx' := (WF_node o).1 ha x hx
          have hy' := (WF_node o).1 hb y hy
          have hz' := (WF_node o).1 hc z hz
          exact ih x y z (below_of o (Or.inl hx'.1) (Or.inr (Or.inl hy'.1))
            (Or.inr (Or.inr hz'.1))) hx'.2 hy'.2 hz'.2

/-- **Trichotomy of the order of well-formed names.** -/
theorem nlt_tri : ∀ a b : Name W, WF o a → WF o b → NLt o a b ∨ a = b ∨ NLt o b a := by
  intro a b
  refine ind3 o (fun a b _ => WF o a → WF o b → NLt o a b ∨ a = b ∨ NLt o b a) ?_ a b a
  intro a b _ ih ha hb
  cases a with
  | node v φ ps =>
    cases b with
    | node v' φ' ps' =>
      rw [nlt_node, nlt_node]
      rcases o.tri v v' with h | rfl | h
      · exact Or.inl (Or.inl h)
      · rcases Form.lt_tri φ φ' with h | rfl | h
        · exact Or.inl (Or.inr ⟨rfl, Or.inl h⟩)
        · have ht : ∀ x ∈ ps, ∀ y ∈ ps', NLt o x y ∨ x = y ∨ NLt o y x := by
            intro x hx y hy
            have hx' := (WF_node o).1 ha x hx
            have hy' := (WF_node o).1 hb y hy
            exact ih x y x (below_of o (Or.inl hx'.1) (Or.inr (Or.inl hy'.1)) (Or.inl hx'.1))
              hx'.2 hy'.2
          rcases slex_tri (NLt o) ps ps' ht with h | rfl | h
          · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl h⟩))
      · exact Or.inr (Or.inr (Or.inl h))

end Name

/-! ## The well-order of `L W` -/

namespace L

variable {W : Type u} (o : WO W)

/-- `n` is the least name of the set `x`. -/
def IsLeastName (x : L o) (n : WName o) : Prop :=
  mk o n = x ∧ ∀ m : WName o, mk o m = x → ¬ Name.NLt o m.1 n.1

theorem exists_leastName (em : ∀ p : Prop, p ∨ ¬ p) (x : L o) : ∃ n, IsLeastName o x n :=
  exists_min em _ (Name.nlt_wf o) (fun n => mk o n = x) (mk_surj o x)

theorem leastName_unique {x : L o} {n n' : WName o} (h : IsLeastName o x n)
    (h' : IsLeastName o x n') : n = n' := by
  rcases Name.nlt_tri o n.1 n'.1 n.2 n'.2 with hl | he | hl
  · exact absurd hl (h'.2 n h.1)
  · exact Subtype.ext he
  · exact absurd hl (h.2 n' h'.1)

/-- **The order of `L W`**: by least names. -/
def lt (x y : L o) : Prop :=
  ∃ n m : WName o, IsLeastName o x n ∧ IsLeastName o y m ∧ Name.NLt o n.1 m.1

/-- **`L.lt` is a well-order** (under excluded middle `em`). Counterpart: Gödel's `<_L`. -/
def ltWO (em : ∀ p : Prop, p ∨ ¬ p) : WO (L o) where
  lt := lt o
  wf := by
    have key : ∀ n : WName o, ∀ x, IsLeastName o x n → Acc (lt o) x := by
      intro n
      induction n using wfInduction (Name.nlt_wf o) with
      | _ n ih =>
        intro x hx
        constructor
        intro y ⟨m, n', hm, hn', hlt⟩
        have := leastName_unique o hn' hx
        subst this
        exact ih m hlt y hm
    constructor
    intro x
    obtain ⟨n, hn⟩ := exists_leastName o em x
    exact key n x hn
  trans := by
    intro x y z ⟨n, m, hn, hm, h1⟩ ⟨m', k, hm', hk, h2⟩
    have := leastName_unique o hm' hm
    subst this
    exact ⟨n, k, hn, hk, Name.nlt_trans o _ _ _ n.2 m'.2 k.2 h1 h2⟩
  tri := by
    intro x y
    obtain ⟨n, hn⟩ := exists_leastName o em x
    obtain ⟨m, hm⟩ := exists_leastName o em y
    rcases Name.nlt_tri o n.1 m.1 n.2 m.2 with h | h | h
    · exact Or.inl ⟨n, m, hn, hm, h⟩
    · have : n = m := Subtype.ext h
      subst this
      exact Or.inr (Or.inl (hn.1.symm.trans hm.1))
    · exact Or.inr (Or.inr ⟨m, n, hm, hn, h⟩)

/-- **`L.lt` is a well-order**: well founded, transitive and trichotomous. -/
theorem lt_wellOrder (em : ∀ p : Prop, p ∨ ¬ p) :
    WellFounded (lt o) ∧ (∀ {x y z : L o}, lt o x y → lt o y z → lt o x z) ∧
      (∀ x y : L o, lt o x y ∨ x = y ∨ lt o y x) :=
  ⟨(ltWO o em).wf, (ltWO o em).trans, (ltWO o em).tri⟩

variable (em : ∀ p : Prop, p ∨ ¬ p) (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α)

/-- The least elements of `S` in `L.lt`. -/
def LeastIn (S : L o → Prop) : Type u := {x : L o // S x ∧ ∀ y, S y → ¬ lt o y x}

include em in
theorem leastIn_subsingleton (S : L o → Prop) : Subsingleton (LeastIn o S) := by
  constructor
  intro ⟨x, hx, hxl⟩ ⟨y, hy, hyl⟩
  apply Subtype.ext
  rcases (ltWO o em).tri x y with h | h | h
  · exact absurd h (hyl x hx)
  · exact h
  · exact absurd h (hxl y hy)

include em in
theorem leastIn_nonempty (S : L o → Prop) (h : ∃ x, S x) : Nonempty (LeastIn o S) := by
  obtain ⟨x, hx, hxl⟩ := exists_min em (lt o) (ltWO o em).wf S h
  exact ⟨⟨x, hx, hxl⟩⟩

/-- **The choice operator of `L W`**: the `L.lt`-least element of a nonempty `S`, returned by
unique choice `uc`. Counterpart: the definable global choice function of `L` (Gödel). -/
def eps (S : L o → Prop) (h : ∃ x, S x) : L o :=
  (uc (LeastIn o S) (leastIn_subsingleton o em S) (leastIn_nonempty o em S h)).1

theorem eps_mem (S : L o → Prop) (h : ∃ x, S x) : S (eps o em uc S h) :=
  (uc (LeastIn o S) (leastIn_subsingleton o em S) (leastIn_nonempty o em S h)).2.1

theorem eps_least (S : L o → Prop) (h : ∃ x, S x) (y : L o) (hy : S y) :
    ¬ lt o y (eps o em uc S h) :=
  (uc (LeastIn o S) (leastIn_subsingleton o em S) (leastIn_nonempty o em S h)).2.2 y hy

/-- **`L.eps` depends on the extension of `S` only.** -/
theorem eps_ext (S T : L o → Prop) (h : ∃ x, S x) (h' : ∃ x, T x) (hST : ∀ x, S x ↔ T x) :
    eps o em uc S h = eps o em uc T h' := by
  have : S = T := funext fun x => propext (hST x)
  subst this
  rfl

end L

end Constructible.Hierarchy
