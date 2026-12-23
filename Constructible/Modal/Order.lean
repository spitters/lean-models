/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Modal.Values

/-!
# The well-order of `U o` and the choice operator `U.eps`

The constructions of `Constructible.Order`, relative to `[Truth]` and for the completed universe `U o`.

The order of names `Name.NLt` compares the stage, then the formula (by its Polish-notation code
`Form.enc : Form → List Nat` in the shortlex order), then the parameter lists in the shortlex
order of `Name.NLt` itself (a structural recursion). On well-formed names it is a well-order
(`Name.nlt_wf`, `Name.nlt_trans`, `Name.nlt_tri`; trichotomy is a statement about syntax and needs
no excluded middle). A set of `U o` is ordered by its least name (`U.IsLeastName`, which exists by
excluded middle relative to the modality and well-foundedness, and is unique by trichotomy): `U.lt`, a
well-order (`U.lt_wellOrder`). For a closed `S : U o → Prop` with `J (∃ x, S x)`, the least element is unique and
unique choice returns it: `U.eps`; `U.eps_mem`, `U.eps_least`, and `U.eps_ext` (the value depends
on the extension of `S` only).

Parameters are compared as names (in the order of names), not as sets in the order at earlier stages;
this avoids a second recursion over the stages.

Counterpart: Gödel's well-order of `L` (Devlin, *Constructibility*, II.3: `<_L` by the least
stage, then the defining formula, then the parameters); Paulson's Isabelle/ZF `L` (the well-order
of `L` in `Constructible/AC_in_L.thy`); Park's staged sets for the stages.
-/

set_option linter.concreteInstances false

namespace Constructible.Modal

open Truth

variable [Truth]

universe u v

/-! ## Lexicographic and shortlex orders of lists -/

/-- The lexicographic order of lists: the first position where the two lists differ decides. A list and
a proper prefix of it are not comparable; in particular `[]` is neither below nor above any list. -/
def Lex {α : Type v} (r : α → α → Prop) : List α → List α → Prop
  | a :: as, b :: bs => J (r a b ∨ (a = b ∧ Lex r as bs))
  | _, _ => J False

/-- The shortlex order: by length, then lexicographically. -/
def SLex {α : Type v} (r : α → α → Prop) (l l' : List α) : Prop :=
  J (l.length < l'.length ∨ (l.length = l'.length ∧ Lex r l l'))

section Lists

variable {α : Type v} (r : α → α → Prop)

theorem lex_nil_right (l : List α) : Lex r l [] → J False := by
  cases l <;> exact id

theorem lex_cons_cons (a b : α) (as bs : List α) :
    Lex r (a :: as) (b :: bs) ↔ J (r a b ∨ (a = b ∧ Lex r as bs)) := Iff.rfl

instance : ∀ l l' : List α, Closed (Lex r l l')
  | _ :: _, _ :: _ => inferInstanceAs (Closed (J _))
  | [], _ => inferInstanceAs (Closed (J _))
  | _ :: _, [] => inferInstanceAs (Closed (J _))

instance (l l' : List α) : Closed (SLex r l l') := inferInstanceAs (Closed (J _))

/-- Accessibility of the lexicographic order on lists of a fixed length whose elements satisfy
`P`, when the elements satisfying `P` are accessible. -/
theorem lex_acc (P : α → Prop) (hP : ∀ a, P a → Truth.Acc (fun x y => P x ∧ r x y) a) :
    ∀ n, ∀ l : List α, l.length = n → (∀ a ∈ l, P a) →
      Truth.Acc (fun l' l => (∀ a ∈ l', P a) ∧ l'.length = l.length ∧ Lex r l' l) l := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    cases l with
    | nil =>
      refine Truth.Acc.intro _ ?_
      intro l' ⟨_, _, h⟩
      exact absurd' (lex_nil_right r l' h)
    | cons _ _ => exact Nat.noConfusion hl
  | succ n ih =>
    intro l hl hPl
    cases l with
    | nil => exact Nat.noConfusion hl
    | cons a t =>
      have key : ∀ a, Truth.Acc (fun x y => P x ∧ r x y) a → P a → ∀ t : List α, t.length = n →
          (∀ b ∈ t, P b) →
          Truth.Acc (fun l' l => (∀ a ∈ l', P a) ∧ l'.length = l.length ∧ Lex r l' l) (a :: t) := by
        intro a hacc
        refine hacc (fun a => P a → ∀ t : List α, t.length = n → (∀ b ∈ t, P b) →
          Truth.Acc (fun l' l => (∀ a ∈ l', P a) ∧ l'.length = l.length ∧ Lex r l' l) (a :: t))
          (fun _ => inferInstance) ?_
        · intro a iha
          intro hPa t ht hPt
          have hAt := ih t ht hPt
          revert ht hPt
          refine hAt (fun t => t.length = n → (∀ b ∈ t, P b) →
            Truth.Acc (fun l' l => (∀ a ∈ l', P a) ∧ l'.length = l.length ∧ Lex r l' l) (a :: t))
            (fun _ => inferInstance) ?_
          · intro t iht
            intro ht hPt
            refine Truth.Acc.intro _ ?_
            intro l' ⟨hP', hlen, hlex⟩
            cases l' with
            | nil => exact Nat.noConfusion hlen
            | cons a' t' =>
              have hPa' : P a' := hP' a' List.mem_cons_self
              have hPt' : ∀ b ∈ t', P b := fun b hb => hP' b (List.mem_cons_of_mem _ hb)
              have hlen' : t'.length = t.length := Nat.succ.inj hlen
              jcases (lex_cons_cons r a' a t' t).1 hlex with h | ⟨rfl, h⟩
              · exact iha a' ⟨hPa', h⟩ hPa' t' (hlen'.trans ht) hPt'
              · exact iht t' ⟨hPt', hlen', h⟩ (hlen'.trans ht) hPt'
      exact key a (hP a (hPl a List.mem_cons_self)) (hPl a List.mem_cons_self) t
        (Nat.succ.inj hl) (fun b hb => hPl b (List.mem_cons_of_mem _ hb))

/-- Accessibility of the shortlex order on lists whose elements satisfy `P`. -/
theorem slex_acc (P : α → Prop) (hP : ∀ a, P a → Truth.Acc (fun x y => P x ∧ r x y) a) :
    ∀ l : List α, (∀ a ∈ l, P a) → Truth.Acc (fun l' l => (∀ a ∈ l', P a) ∧ SLex r l' l) l := by
  have main : ∀ n, ∀ l : List α, l.length = n → (∀ a ∈ l, P a) →
      Truth.Acc (fun l' l => (∀ a ∈ l', P a) ∧ SLex r l' l) l := by
    intro n
    induction n using Nat.lt_wfRel.wf.induction with
    | _ n ihn =>
      intro l hl hPl
      have hA := lex_acc r P hP n l hl hPl
      revert hl hPl
      refine hA (fun l => l.length = n → (∀ a ∈ l, P a) →
        Truth.Acc (fun l' l => (∀ a ∈ l', P a) ∧ SLex r l' l) l) (fun _ => inferInstance) ?_
      · intro l ihl
        intro hl hPl
        refine Truth.Acc.intro _ ?_
        intro l' ⟨hP', hs⟩
        jcases hs with hs | ⟨hlen, hlex⟩
        · exact ihn l'.length (hl ▸ hs) l' rfl hP'
        · exact ihl l' ⟨hP', hlen, hlex⟩ (hlen.trans hl) hP'
  intro l hl
  exact main l.length l rfl hl

theorem lex_trans : ∀ l1 l2 l3 : List α,
    (∀ x ∈ l1, ∀ y ∈ l2, ∀ z ∈ l3, r x y → r y z → r x z) →
    Lex r l1 l2 → Lex r l2 l3 → Lex r l1 l3 := by
  intro l1
  induction l1 with
  | nil => intro l2 l3 _ h; exact absurd' h
  | cons a as ih =>
    intro l2 l3 ht h12 h23
    cases l2 with
    | nil => exact absurd' h12
    | cons b bs =>
      cases l3 with
      | nil => exact absurd' h23
      | cons c cs =>
        rw [lex_cons_cons] at h12 h23 ⊢
        have tabc := ht a List.mem_cons_self b List.mem_cons_self c List.mem_cons_self
        jcases h12 with k12 | ⟨rfl, k12⟩ <;> jcases h23 with k23 | ⟨rfl, k23⟩
        · exact ret (Or.inl (tabc k12 k23))
        · exact ret (Or.inl k12)
        · exact ret (Or.inl k23)
        · refine ret (Or.inr ⟨rfl, ih bs cs ?_ k12 k23⟩)
          intro x hx y hy z hz
          exact ht x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) z
            (List.mem_cons_of_mem _ hz)

theorem slex_trans (l1 l2 l3 : List α)
    (ht : ∀ x ∈ l1, ∀ y ∈ l2, ∀ z ∈ l3, r x y → r y z → r x z)
    (h12 : SLex r l1 l2) (h23 : SLex r l2 l3) : SLex r l1 l3 := by
  unfold SLex at *
  jcases h12 with h12 | ⟨e12, h12⟩ <;> jcases h23 with h23 | ⟨e23, h23⟩
  · exact ret (Or.inl (Nat.lt_trans h12 h23))
  · exact ret (Or.inl (e23 ▸ h12))
  · exact ret (Or.inl (e12 ▸ h23))
  · exact ret (Or.inr ⟨e12.trans e23, lex_trans r l1 l2 l3 ht h12 h23⟩)

theorem lex_tri : ∀ l1 l2 : List α, l1.length = l2.length →
    (∀ x ∈ l1, ∀ y ∈ l2, J (r x y ∨ x = y ∨ r y x)) →
    J (Lex r l1 l2 ∨ l1 = l2 ∨ Lex r l2 l1) := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 hl _
    cases l2 with
    | nil => exact ret (Or.inr (Or.inl rfl))
    | cons _ _ => exact Nat.noConfusion hl
  | cons a as ih =>
    intro l2 hl ht
    cases l2 with
    | nil => exact Nat.noConfusion hl
    | cons b bs =>
      rw [lex_cons_cons, lex_cons_cons]
      jcases ht a List.mem_cons_self b List.mem_cons_self with h | rfl | h
      · exact ret (Or.inl (ret (Or.inl h)))
      · jcases ih bs (Nat.succ.inj hl) (fun x hx y hy =>
            ht x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) with h | rfl | h
        · exact ret (Or.inl (ret (Or.inr ⟨rfl, h⟩)))
        · exact ret (Or.inr (Or.inl rfl))
        · exact ret (Or.inr (Or.inr (ret (Or.inr ⟨rfl, h⟩))))
      · exact ret (Or.inr (Or.inr (ret (Or.inl h))))

theorem slex_tri (l1 l2 : List α) (ht : ∀ x ∈ l1, ∀ y ∈ l2, J (r x y ∨ x = y ∨ r y x)) :
    J (SLex r l1 l2 ∨ l1 = l2 ∨ SLex r l2 l1) := by
  unfold SLex
  rcases Nat.lt_trichotomy l1.length l2.length with h | h | h
  · exact ret (Or.inl (ret (Or.inl h)))
  · jcases lex_tri r l1 l2 h ht with h' | h' | h'
    · exact ret (Or.inl (ret (Or.inr ⟨h, h'⟩)))
    · exact ret (Or.inr (Or.inl h'))
    · exact ret (Or.inr (Or.inr (ret (Or.inr ⟨h.symm, h'⟩))))
  · exact ret (Or.inr (Or.inr (ret (Or.inl h))))

end Lists

/-- A minimal element of a nonempty predicate under a well-founded relation, by excluded
middle. -/
theorem exists_min {α : Type v} (r : α → α → Prop)
    (hwf : Truth.WF r) (S : α → Prop) (h : J (∃ a, S a)) :
    J (∃ a, S a ∧ ∀ b, S b → r b a → J False) := by
  jcases em (∃ a, S a ∧ ∀ b, S b → r b a → J False) with h' | h'
  · exact ret h'
  · apply absurd'
    jobtain ⟨a, ha⟩ := h
    have : ∀ a, S a → J False := by
      intro a
      refine hwf.induction (C := fun a => S a → J False) a ?_
      · intro a ih
        intro hSa
        jcases em (∃ b, S b ∧ r b a) with ⟨b, hb, hba⟩ | hn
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

omit [Truth] in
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

omit [Truth] in
theorem Form.enc_inj {φ ψ : Form} (h : φ.enc = ψ.enc) : φ = ψ :=
  (Form.enc_append_inj φ ψ [] [] (by simpa using h)).1

/-- The order of formulas: shortlex on the codes. -/
def Form.lt (φ ψ : Form) : Prop := SLex (· < ·) φ.enc ψ.enc

instance (φ ψ : Form) : Closed (Form.lt φ ψ) := inferInstanceAs (Closed (SLex _ _ _))

theorem Form.lt_acc (φ : Form) :
    Truth.Acc (fun φ' φ => (∀ a ∈ φ'.enc, True) ∧ SLex (· < ·) φ'.enc φ.enc) φ := by
  have h := slex_acc (α := Nat) (· < ·) (fun _ => True)
    (fun a _ => (Truth.Acc.of_acc (Nat.lt_wfRel.wf.apply a)).sub (fun h => h.2)) φ.enc
    (fun _ _ => trivial)
  exact h.inv Form.enc

theorem Form.lt_trans {φ ψ χ : Form} (h1 : Form.lt φ ψ) (h2 : Form.lt ψ χ) : Form.lt φ χ :=
  slex_trans _ _ _ _ (fun _ _ _ _ _ _ => Nat.lt_trans) h1 h2

theorem Form.lt_tri (φ ψ : Form) : J (Form.lt φ ψ ∨ φ = ψ ∨ Form.lt ψ φ) := by
  jcases slex_tri (α := Nat) (· < ·) φ.enc ψ.enc (fun x _ y _ => ret (Nat.lt_trichotomy x y)) with
    h | h | h
  · exact ret (Or.inl h)
  · exact ret (Or.inr (Or.inl (Form.enc_inj h)))
  · exact ret (Or.inr (Or.inr h))

/-! ## The order of names -/

namespace Name

variable {W : Type u} (o : WO W)

mutual
/-- The order of names: stage, then formula, then parameters (shortlex). -/
def NLt : Name W → Name W → Prop
  | node w φ ps, node w' φ' ps' =>
      J (o.lt w w' ∨ (w = w' ∧ J (Form.lt φ φ' ∨ (φ = φ' ∧
        J (ps.length < ps'.length ∨ (ps.length = ps'.length ∧ NLex ps ps'))))))
/-- The lexicographic order of parameter lists. -/
def NLex : List (Name W) → List (Name W) → Prop
  | a :: as, b :: bs => J (NLt a b ∨ (a = b ∧ NLex as bs))
  | _, _ => J False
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
      J (o.lt w w' ∨ (w = w' ∧ J (Form.lt φ φ' ∨ (φ = φ' ∧ SLex (NLt o) ps ps')))) := by
  simp only [NLt, SLex, nlex_iff]

instance (a b : Name W) : Closed (NLt o a b) := by
  cases a with
  | node w φ ps =>
    cases b with
    | node w' φ' ps' => exact Closed.of_iff (nlt_node o)

/-- The order of names restricted to well-formed names on the left. -/
def RelP (x y : Name W) : Prop := WF o x ∧ NLt o x y

theorem relP_acc : ∀ w : W, ∀ n : Name W, WF o n → n.stage = w → Truth.Acc (RelP o) n := by
  intro w
  refine o.wf.induction w ?_
  · intro w ih
    intro n hn hw
    cases n with
    | node v φ ps =>
      simp only [stage] at hw
      subst hw
      let P : Name W → Prop := fun a => WF o a ∧ o.lt a.stage v
      have hP : ∀ a, P a → Truth.Acc (fun x y => P x ∧ NLt o x y) a := fun a ha =>
        (ih a.stage ha.2 a ha.1 rfl).sub (fun h => ⟨h.1.1, h.2⟩)
      have hps : ∀ p ∈ ps, P p := fun p hp => ⟨((WF_node o).1 hn p hp).2, ((WF_node o).1 hn p hp).1⟩
      -- outer induction on the formula, inner on the parameters
      have key : ∀ φ, Truth.Acc (fun φ' φ => (∀ a ∈ φ'.enc, True) ∧ SLex (· < ·) φ'.enc φ.enc) φ →
          ∀ ps, (∀ p ∈ ps, P p) → Truth.Acc (RelP o) (node v φ ps) := by
        intro φ hφ
        refine hφ (fun φ => ∀ ps, (∀ p ∈ ps, P p) → Truth.Acc (RelP o) (node v φ ps))
          (fun _ => inferInstance) ?_
        · intro φ ihφ
          intro ps hps
          have hA := slex_acc (NLt o) P hP ps hps
          revert hps
          refine hA (fun ps => (∀ p ∈ ps, P p) → Truth.Acc (RelP o) (node v φ ps))
            (fun _ => inferInstance) ?_
          · intro ps ihps
            intro hps
            refine Truth.Acc.intro _ ?_
            intro m ⟨hm, hlt⟩
            cases m with
            | node v' φ' ps' =>
              have hps' : ∀ p ∈ ps', o.lt p.stage v' ∧ WF o p := (WF_node o).1 hm
              jcases (nlt_node o).1 hlt with h | ⟨rfl, h⟩
              · exact ih v' h _ hm rfl
              · jcases h with k | ⟨rfl, k⟩
                · exact ihφ φ' ⟨fun _ _ => trivial, k⟩ ps' fun p hp => ⟨(hps' p hp).2, (hps' p hp).1⟩
                · exact ihps ps' ⟨fun p hp => ⟨(hps' p hp).2, (hps' p hp).1⟩, k⟩
                    fun p hp => ⟨(hps' p hp).2, (hps' p hp).1⟩
      exact key φ (Form.lt_acc φ) ps hps

/-- **The order of well-formed names is well founded.** -/
theorem nlt_wf : Truth.WF (fun a b : WName o => NLt o a.1 b.1) := by
  have conv : ∀ n, Truth.Acc (RelP o) n → ∀ h : WF o n,
      Truth.Acc (fun a b : WName o => NLt o a.1 b.1) ⟨n, h⟩ := by
    intro n hacc
    refine hacc (fun n => ∀ h : WF o n, Truth.Acc (fun a b : WName o => NLt o a.1 b.1) ⟨n, h⟩)
      (fun _ => inferInstance) ?_
    · intro n ihn
      intro h
      refine Truth.Acc.intro _ ?_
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
        jcases hab with h1 | ⟨rfl, h1⟩ <;> jcases hbc with h2 | ⟨rfl, h2⟩
        · exact ret (Or.inl (o.trans h1 h2))
        · exact ret (Or.inl h1)
        · exact ret (Or.inl h2)
        · refine ret (Or.inr ⟨rfl, ?_⟩)
          jcases h1 with k1 | ⟨rfl, k1⟩ <;> jcases h2 with k2 | ⟨rfl, k2⟩
          · exact ret (Or.inl (Form.lt_trans k1 k2))
          · exact ret (Or.inl k1)
          · exact ret (Or.inl k2)
          · refine ret (Or.inr ⟨rfl, slex_trans _ _ _ _ ?_ k1 k2⟩)
            intro x hx y hy z hz
            have hx' := (WF_node o).1 ha x hx
            have hy' := (WF_node o).1 hb y hy
            have hz' := (WF_node o).1 hc z hz
            exact ih x y z (below_of o (Or.inl hx'.1) (Or.inr (Or.inl hy'.1))
              (Or.inr (Or.inr hz'.1))) hx'.2 hy'.2 hz'.2

/-- **Trichotomy of the order of well-formed names.** -/
theorem nlt_tri : ∀ a b : Name W, WF o a → WF o b → J (NLt o a b ∨ a = b ∨ NLt o b a) := by
  intro a b
  refine ind3 o (fun a b _ => WF o a → WF o b → J (NLt o a b ∨ a = b ∨ NLt o b a)) ?_ a b a
  intro a b _ ih ha hb
  cases a with
  | node v φ ps =>
    cases b with
    | node v' φ' ps' =>
      rw [nlt_node, nlt_node]
      jcases o.tri v v' with h | rfl | h
      · exact ret (Or.inl (ret (Or.inl h)))
      · jcases Form.lt_tri φ φ' with h | rfl | h
        · exact ret (Or.inl (ret (Or.inr ⟨rfl, ret (Or.inl h)⟩)))
        · have ht : ∀ x ∈ ps, ∀ y ∈ ps', J (NLt o x y ∨ x = y ∨ NLt o y x) := by
            intro x hx y hy
            have hx' := (WF_node o).1 ha x hx
            have hy' := (WF_node o).1 hb y hy
            exact ih x y x (below_of o (Or.inl hx'.1) (Or.inr (Or.inl hy'.1)) (Or.inl hx'.1))
              hx'.2 hy'.2
          jcases slex_tri (NLt o) ps ps' ht with h | rfl | h
          · exact ret (Or.inl (ret (Or.inr ⟨rfl, ret (Or.inr ⟨rfl, h⟩)⟩)))
          · exact ret (Or.inr (Or.inl rfl))
          · exact ret (Or.inr (Or.inr (ret (Or.inr ⟨rfl, ret (Or.inr ⟨rfl, h⟩)⟩))))
        · exact ret (Or.inr (Or.inr (ret (Or.inr ⟨rfl, ret (Or.inl h)⟩))))
      · exact ret (Or.inr (Or.inr (ret (Or.inl h))))

end Name

/-! ## The well-order of `U o` -/

namespace U

variable [HasUC.{u}] {W : Type u} (o : WO W)

/-- `n` is the least name of the set `x`. -/
def IsLeastName (x : U o) (n : WName o) : Prop :=
  mk o n = x ∧ ∀ m : WName o, mk o m = x → Name.NLt o m.1 n.1 → J False

theorem exists_leastName (x : U o) : J (∃ n, IsLeastName o x n) :=
  exists_min _ (Name.nlt_wf o) (fun n => mk o n = x) (mk_surj o x)

theorem leastName_unique {x : U o} {n n' : WName o} (h : IsLeastName o x n)
    (h' : IsLeastName o x n') : J (n = n') := by
  jcases Name.nlt_tri o n.1 n'.1 n.2 n'.2 with hl | he | hl
  · exact absurd' (h'.2 n h.1 hl)
  · exact ret (Subtype.ext he)
  · exact absurd' (h.2 n' h'.1 hl)

/-- **The order of `U o`**: by least names. -/
def lt (x y : U o) : Prop :=
  J (∃ n m : WName o, IsLeastName o x n ∧ IsLeastName o y m ∧ Name.NLt o n.1 m.1)

instance (x y : U o) : Closed (lt o x y) := inferInstanceAs (Closed (J _))

/-- **`U.lt` is a well-order.** Counterpart: Gödel's `<_L`. -/
def ltWO : WO (U o) where
  lt := lt o
  lt_closed _ _ := inferInstance
  wf := by
    have key : ∀ n : WName o, ∀ x, IsLeastName o x n → Truth.Acc (lt o) x := by
      intro n
      refine (Name.nlt_wf o).induction (C := fun n => ∀ x, IsLeastName o x n → Truth.Acc (lt o) x) n ?_
      · intro n ih
        intro x hx
        refine Truth.Acc.intro _ ?_
        intro y h
        jobtain ⟨m, n', hm, hn', hlt⟩ := h
        jobtain rfl := leastName_unique o hn' hx
        exact ih m hlt y hm
    constructor
    intro x
    jobtain ⟨n, hn⟩ := exists_leastName o x
    exact key n x hn
  trans := by
    intro x y z h h'
    jobtain ⟨n, m, hn, hm, h1⟩ := h
    jobtain ⟨m', k, hm', hk, h2⟩ := h'
    jobtain rfl := leastName_unique o hm' hm
    exact ret ⟨n, k, hn, hk, Name.nlt_trans o _ _ _ n.2 m'.2 k.2 h1 h2⟩
  tri := by
    intro x y
    jobtain ⟨n, hn⟩ := exists_leastName o x
    jobtain ⟨m, hm⟩ := exists_leastName o y
    jcases Name.nlt_tri o n.1 m.1 n.2 m.2 with h | h | h
    · exact ret (Or.inl (ret ⟨n, m, hn, hm, h⟩))
    · have : n = m := Subtype.ext h
      subst this
      exact ret (Or.inr (Or.inl (hn.1.symm.trans hm.1)))
    · exact ret (Or.inr (Or.inr (ret ⟨m, n, hm, hn, h⟩)))

/-- **`U.lt` is a well-order**: well founded, transitive and trichotomous. -/
theorem lt_wellOrder :
    Truth.WF (lt o) ∧ (∀ {x y z : U o}, lt o x y → lt o y z → lt o x z) ∧
      (∀ x y : U o, J (lt o x y ∨ x = y ∨ lt o y x)) :=
  ⟨(ltWO o).wf, (ltWO o).trans, (ltWO o).tri⟩

/-- The least elements of `S` in `U.lt`. -/
def LeastIn (S : U o → Prop) (x : U o) : Prop := S x ∧ ∀ y, S y → lt o y x → J False

instance (S : U o → Prop) [∀ x, Closed (S x)] (x : U o) : Closed (LeastIn o S x) :=
  inferInstanceAs (Closed (S x ∧ ∀ y, S y → lt o y x → J False))

theorem leastIn_subsingleton (S : U o → Prop) (x y : U o) (hx : LeastIn o S x) (hy : LeastIn o S y) : x = y := by
  jcases (ltWO o).tri x y with h | h | h
  · exact absurd' (hy.2 x hx.1 h)
  · exact h
  · exact absurd' (hx.2 y hy.1 h)

theorem leastIn_nonempty (S : U o → Prop) (h : J (∃ x, S x)) : J (∃ x, LeastIn o S x) :=
  exists_min (lt o) (ltWO o).wf S h

/-- **The choice operator of `U o`**: the `U.lt`-least element of a nonempty closed `S`, returned by
unique choice. Counterpart: the definable global choice function of `L` (Gödel). -/
def eps (S : U o → Prop) [∀ x, Closed (S x)] (h : J (∃ x, S x)) : U o :=
  the o (LeastIn o S) (leastIn_nonempty o S h) (leastIn_subsingleton o S)

variable (S : U o → Prop) [∀ x, Closed (S x)] (h : J (∃ x, S x))

theorem eps_mem : S (eps o S h) :=
  (the_spec o (LeastIn o S) (leastIn_nonempty o S h) (leastIn_subsingleton o S)).1

theorem eps_least (y : U o) (hy : S y) : lt o y (eps o S h) → J False :=
  (the_spec o (LeastIn o S) (leastIn_nonempty o S h) (leastIn_subsingleton o S)).2 y hy

/-- **`U.eps` depends on the extension of `S` only.** -/
theorem eps_ext (T : U o → Prop) [∀ x, Closed (T x)] (h' : J (∃ x, T x)) (hST : ∀ x, S x ↔ T x) :
    eps o S h = eps o T h' := by
  have : S = T := funext fun x => propext (hST x)
  subst this
  rfl

end U

end Constructible.Modal
