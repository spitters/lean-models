/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Imports
import Lean.Elab.Tactic.Basic

/-!
# Linear arithmetic on `Nat` without the axiom of choice

The proofs of `omega` in core depend on `Classical.choice`. In the namespace `Constructible` the tactic
`omega` is replaced by `nat_arith`, whose proofs depend on `propext` at most.

* `Arithmetic.Term`: linear terms, with their value `Term.eval` and their list of coefficients `Term.poly`;
* `Arithmetic.contradiction`: a list of inequalities, each with a multiplier, is contradictory if the sum of the
  left sides exceeds the sum of the right sides in every coefficient and by at least one in the constant. The
  condition is a computation (`check`);
* `nat_arith`: finds the multipliers by elimination of variables (Fourier–Motzkin). It uses the hypotheses that are
  built from `=`, `≤`, `<` on `Nat` with `∧`, `∨`, `¬`, treats subtraction, `min` and `max` by cases, and other terms as
  variables. It does not use divisibility.

Counterpart: the certificates of Farkas' lemma, as in `linarith` of Mathlib.
-/

namespace Constructible.Arithmetic

/-! ## The certificates -/

/-- The value of a variable; `0` outside the list. -/
def value : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: v, n + 1 => value v n

/-- Linear terms. -/
inductive Term where
  | var (i : Nat)
  | const (n : Nat)
  | add (s t : Term)
  | mul (k : Nat) (t : Term)
  deriving Lean.ToExpr, Inhabited

/-- The value of a term. -/
def Term.eval (v : List Nat) : Term → Nat
  | .var i => value v i
  | .const n => n
  | .add s t => s.eval v + t.eval v
  | .mul k t => k * t.eval v

/-- The value of a list of coefficients. -/
def dot : List Nat → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: p, x :: v => a * x + dot p v

/-- The sum of two lists of coefficients. -/
def add : List Nat → List Nat → List Nat
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q

/-- A multiple of a list of coefficients. -/
def smul (k : Nat) : List Nat → List Nat
  | [] => []
  | a :: p => k * a :: smul k p

/-- The coefficients of a variable. -/
def single : Nat → List Nat
  | 0 => [1]
  | n + 1 => 0 :: single n

/-- The coefficients of a term; the first one is the constant. -/
def Term.poly : Term → List Nat
  | .var i => 0 :: single i
  | .const n => [n]
  | .add s t => Arithmetic.add s.poly t.poly
  | .mul k t => smul k t.poly

/-- Comparison of all coefficients. -/
def leAll : List Nat → List Nat → Bool
  | [], _ => true
  | a :: p, [] => Nat.ble a 0 && leAll p []
  | a :: p, b :: q => Nat.ble a b && leAll p q

theorem dot_nil (p : List Nat) : dot p [] = 0 := by cases p <;> rfl

theorem dot_add : ∀ p q v : List Nat, dot (add p q) v = dot p v + dot q v
  | [], q, v => (Nat.zero_add _).symm
  | a :: p, [], v => rfl
  | a :: p, b :: q, [] => rfl
  | a :: p, b :: q, x :: v => by
    show (a + b) * x + dot (add p q) v = (a * x + dot p v) + (b * x + dot q v)
    rw [dot_add p q v, Nat.add_mul, Nat.add_add_add_comm]

theorem dot_smul (k : Nat) : ∀ p v : List Nat, dot (smul k p) v = k * dot p v
  | [], v => rfl
  | a :: p, [] => rfl
  | a :: p, x :: v => by
    show k * a * x + dot (smul k p) v = k * (a * x + dot p v)
    rw [dot_smul k p v, Nat.mul_add, Nat.mul_assoc]

theorem dot_single : ∀ (n : Nat) (v : List Nat), dot (single n) v = value v n
  | 0, [] => rfl
  | n + 1, [] => rfl
  | 0, x :: v => by
    show 1 * x + dot [] v = x
    rw [Nat.one_mul]
    rfl
  | n + 1, x :: v => by
    show 0 * x + dot (single n) v = value v n
    rw [dot_single n v, Nat.zero_mul, Nat.zero_add]

theorem dot_poly (v : List Nat) : ∀ t : Term, dot t.poly (1 :: v) = t.eval v
  | .var i => by
    show 0 * 1 + dot (single i) v = value v i
    rw [dot_single, Nat.zero_mul, Nat.zero_add]
  | .const n => by
    show n * 1 + dot [] v = n
    rw [Nat.mul_one]
    rfl
  | .add s t => by
    show dot (add s.poly t.poly) (1 :: v) = s.eval v + t.eval v
    rw [dot_add, dot_poly v s, dot_poly v t]
  | .mul k t => by
    show dot (smul k t.poly) (1 :: v) = k * t.eval v
    rw [dot_smul, dot_poly v t]

theorem leAll_sound : ∀ p q v : List Nat, leAll p q = true → dot p v ≤ dot q v
  | [], q, v, _ => Nat.zero_le _
  | a :: p, [], [], _ => Nat.le_refl _
  | a :: p, [], x :: v, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have h3 : a = 0 := Nat.le_zero.1 (Nat.le_of_ble_eq_true h1)
    have h4 : dot p v ≤ 0 := leAll_sound p [] v h2
    show a * x + dot p v ≤ 0
    rw [h3, Nat.zero_mul, Nat.zero_add]
    exact h4
  | a :: p, b :: q, [], _ => Nat.le_refl _
  | a :: p, b :: q, x :: v, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact Nat.add_le_add (Nat.mul_le_mul_right x (Nat.le_of_ble_eq_true h1)) (leAll_sound p q v h2)

/-- An inequality `lhs ≤ rhs` with a multiplier. -/
structure Ineq where
  /-- The multiplier. -/
  mult : Nat
  /-- The left side. -/
  lhs : Term
  /-- The right side. -/
  rhs : Term
  deriving Lean.ToExpr

/-- All inequalities hold. -/
def Holds (v : List Nat) : List Ineq → Prop
  | [] => True
  | c :: l => c.lhs.eval v ≤ c.rhs.eval v ∧ Holds v l

/-- The coefficients of the sum of the left sides. -/
def sumLeft : List Ineq → List Nat
  | [] => []
  | c :: l => add (smul c.mult c.lhs.poly) (sumLeft l)

/-- The coefficients of the sum of the right sides. -/
def sumRight : List Ineq → List Nat
  | [] => []
  | c :: l => add (smul c.mult c.rhs.poly) (sumRight l)

/-- The sum of the left sides exceeds the sum of the right sides. -/
def check (l : List Ineq) : Bool := leAll (add [1] (sumRight l)) (sumLeft l)

theorem sum_le (v : List Nat) : ∀ l : List Ineq, Holds v l → dot (sumLeft l) (1 :: v) ≤ dot (sumRight l) (1 :: v)
  | [], _ => Nat.le_refl _
  | c :: l, h => by
    show dot (add _ _) _ ≤ dot (add _ _) _
    rw [dot_add, dot_add, dot_smul, dot_smul, dot_poly, dot_poly]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h.1) (sum_le v l h.2)

/-- **Inequalities with a certificate are contradictory.** -/
theorem contradiction (v : List Nat) (l : List Ineq) (h : Holds v l) (c : check l = true) : False := by
  have h1 := leAll_sound _ _ (1 :: v) c
  rw [dot_add] at h1
  have h2 : dot [1] (1 :: v) = 1 := rfl
  rw [h2, Nat.add_comm] at h1
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 (sum_le v l h))

/-! ## The cases -/

theorem le_of_false {a b : Nat} (h : b < a → False) : a ≤ b := (Nat.lt_or_ge b a).elim (fun k => (h k).elim) id
theorem lt_of_false {a b : Nat} (h : b ≤ a → False) : a < b := (Nat.lt_or_ge a b).elim id fun k => (h k).elim
theorem eq_of_false {a b : Nat} (h : a < b → False) (h' : b < a → False) : a = b :=
  Nat.le_antisymm (le_of_false h') (le_of_false h)
theorem lt_of_not_le' {a b : Nat} (h : ¬ a ≤ b) : b < a := lt_of_false h
theorem le_of_not_lt' {a b : Nat} (h : ¬ a < b) : b ≤ a := le_of_false h
theorem lt_or_lt_of_ne {a b : Nat} (h : ¬ a = b) : a < b ∨ b < a :=
  (Nat.lt_trichotomy a b).elim Or.inl fun k => k.elim (fun e => (h e).elim) Or.inr
theorem not_or' {p q : Prop} (h : ¬ (p ∨ q)) : ¬ p ∧ ¬ q := ⟨fun k => h (.inl k), fun k => h (.inr k)⟩
theorem not_and' {p q : Prop} [Decidable p] (h : ¬ (p ∧ q)) : ¬ p ∨ ¬ q :=
  if k : p then .inr fun k' => h ⟨k, k'⟩ else .inl k
theorem of_false {p : Prop} [d : Decidable p] (h : ¬ p → False) : p := match d with
  | isTrue k => k
  | isFalse k => (h k).elim

theorem sub_cases (a b : Nat) : (a ≤ b ∧ a - b = 0) ∨ (b ≤ a ∧ a - b + b = a) :=
  (Nat.le_total a b).elim (fun h => .inl ⟨h, Nat.sub_eq_zero_of_le h⟩) fun h => .inr ⟨h, Nat.sub_add_cancel h⟩
theorem max_cases (a b : Nat) : (a ≤ b ∧ max a b = b) ∨ (b ≤ a ∧ max a b = a) :=
  (Nat.le_total a b).elim (fun h => .inl ⟨h, Nat.max_eq_right h⟩) fun h => .inr ⟨h, Nat.max_eq_left h⟩
theorem min_cases (a b : Nat) : (a ≤ b ∧ min a b = a) ∨ (b ≤ a ∧ min a b = b) :=
  (Nat.le_total a b).elim (fun h => .inl ⟨h, Nat.min_eq_left h⟩) fun h => .inr ⟨h, Nat.min_eq_right h⟩

/-! ## The search for the multipliers -/

/-- An inequality `∑ coef ≤ 0`, the coefficient `0` being the constant, with the multipliers of the hypotheses it is
a sum of. -/
structure Row where
  /-- The coefficients. -/
  coef : Array Int
  /-- The multipliers. -/
  mult : Array Nat
  deriving BEq, Inhabited

/-- The row is contradictory for natural numbers. -/
def Row.isFalse (r : Row) : Bool := 0 < r.coef[0]! && (r.coef.toList.drop 1).all (0 ≤ ·)

/-- A linear combination of two rows. -/
def Row.combine (a b : Nat) (r s : Row) : Row :=
  { coef := r.coef.zipWith (fun x y => a * x + b * y) s.coef
    mult := r.mult.zipWith (fun x y => a * x + b * y) s.mult }

/-- Elimination of the variables from `rows`; the result is a list of multipliers. -/
partial def eliminate (rows : Array Row) (vars : List Nat) : Option (Array Nat) := Id.run do
  if let some r := rows.find? Row.isFalse then return some r.mult
  -- the variable with the fewest combinations
  let cost (j : Nat) : Nat :=
    (rows.filter fun r => decide ((0 : Int) < r.coef[j]!)).size *
      (rows.filter fun r => decide (r.coef[j]! < (0 : Int))).size
  let v :: rest := vars | return none
  let j := rest.foldl (init := v) fun k j => if cost j < cost k then j else k
  let mut new := #[]
  for r in rows do
    let a := r.coef[j]!
    if a = 0 then new := new.push r
    else if 0 < a then
      new := new.push { r with coef := r.coef.set! j 0 }
      for s in rows do
        let b := s.coef[j]!
        if b < 0 then
          let t := Row.combine b.natAbs a.natAbs r s
          unless new.contains t do new := new.push t
  return eliminate new (vars.erase j)

open Lean Meta Elab Tactic

/-- The state of the reification: the variables. -/
abbrev AtomM' := StateT (Array Expr) MetaM

/-- The variable of a term. -/
def atom (e : Expr) : AtomM' Term := do
  let s ← get
  for h : i in [0:s.size] do
    if ← isDefEq s[i] e then return .var i
  set (s.push e)
  return .var s.size

/-- A term of `Nat` as a linear term. -/
partial def reify (e : Expr) : AtomM' Term := do
  let e ← instantiateMVars e
  if let some n := e.nat? then return .const n
  if let some n := e.rawNatLit? then return .const n
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return .add (← reify a) (← reify b)
  | (``Nat.add, #[a, b]) => return .add (← reify a) (← reify b)
  | (``Nat.succ, #[a]) => return .add (← reify a) (.const 1)
  | (``Nat.zero, #[]) => return .const 0
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    if let some k := a.nat? then return .mul k (← reify b)
    atom e
  | _ => atom e

/-- The terms with a defining disjunction that occur in a linear term. -/
partial def special (e : Expr) : MetaM (Array (Expr × Expr)) := do
  match (← instantiateMVars e).getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return (← special a) ++ (← special b)
  | (``Nat.succ, #[a]) => special a
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return (← special a) ++ (← special b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
    return ((← special a) ++ (← special b)).push (e, mkApp2 (mkConst ``sub_cases) a b)
  | (``Max.max, #[_, _, a, b]) =>
    return ((← special a) ++ (← special b)).push (e, mkApp2 (mkConst ``max_cases) a b)
  | (``Min.min, #[_, _, a, b]) =>
    return ((← special a) ++ (← special b)).push (e, mkApp2 (mkConst ``min_cases) a b)
  | (``Fin.val, #[_, i]) => return #[(e, ← mkAppM ``Fin.isLt #[i])]
  | _ => return #[]

/-- The coefficients of a term as integers. -/
def Term.coef (n : Nat) (t : Term) : Array Int :=
  let p := t.poly.toArray
  (Array.range (n + 1)).map fun i => (p.getD i 0 : Nat)

/-- The facts used by the tactic. -/
structure Facts where
  /-- Inequalities: the proof and the two sides. -/
  ineqs : Array (Expr × Expr × Expr) := #[]
  /-- Disjunctions. -/
  cases : List Expr := []
  /-- The terms whose defining disjunction is present. -/
  seen : Array Expr := #[]

/-- Is this the type `Nat`? -/
def isNat (e : Expr) : MetaM Bool := return (← whnfR e).isConstOf ``Nat

mutual

/-- Adds an inequality. -/
partial def Facts.addIneq (f : Facts) (h a b : Expr) : MetaM Facts := do
  let mut f := { f with ineqs := f.ineqs.push (h, a, b) }
  for (e, d) in (← special a) ++ (← special b) do
    unless f.seen.contains e do
      f := { f with seen := f.seen.push e }
      f ← f.addFact d
  return f

/-- Adds a proved proposition. -/
partial def Facts.addFact (f : Facts) (h : Expr) : MetaM Facts := do
  let t ← whnfR (← instantiateMVars (← inferType h))
  match t.getAppFnArgs with
  | (``LE.le, #[ty, _, a, b]) => if ← isNat ty then f.addIneq h a b else return f
  | (``LT.lt, #[ty, _, a, b]) =>
    if ← isNat ty then f.addIneq h (← mkAppM ``HAdd.hAdd #[a, mkNatLit 1]) b else return f
  | (``Eq, #[ty, a, b]) =>
    if ← isNat ty then
      (← f.addIneq (← mkAppM ``Nat.le_of_eq #[h]) a b).addIneq
        (← mkAppM ``Nat.le_of_eq #[← mkEqSymm h]) b a
    else return f
  | (``And, #[_, _]) => (← f.addFact (← mkAppM ``And.left #[h])).addFact (← mkAppM ``And.right #[h])
  | (``Or, #[_, _]) => return { f with cases := f.cases ++ [h] }
  | (``Ne, #[ty, _, _]) =>
    if ← isNat ty then f.addFact (← mkAppM ``lt_or_lt_of_ne #[h]) else return f
  | (``Not, #[p]) =>
    let p ← whnfR p
    match p.getAppFnArgs with
    | (``LE.le, #[ty, _, a, b]) =>
      if ← isNat ty then f.addFact (mkApp3 (mkConst ``lt_of_not_le') a b h) else return f
    | (``LT.lt, #[ty, _, a, b]) =>
      if ← isNat ty then f.addFact (mkApp3 (mkConst ``le_of_not_lt') a b h) else return f
    | (``Eq, #[ty, a, b]) =>
      if ← isNat ty then f.addFact (mkApp3 (mkConst ``lt_or_lt_of_ne) a b h) else return f
    | (``Or, #[p, q]) => f.addFact (mkApp3 (mkConst ``not_or') p q h)
    | (``And, #[_, _]) => try f.addFact (← mkAppM ``not_and' #[h]) catch _ => return f
    | _ => return f
  | _ => return f

end

/-- A proof of `False` from inequalities. -/
def refute (f : Facts) : MetaM (Option Expr) := do
  let act : AtomM' (Array (Term × Term)) :=
    f.ineqs.mapM fun (_, a, b) => return (← reify a, ← reify b)
  let (ts, atoms) ← act.run #[]
  let m := ts.size
  let rows := ts.mapIdx fun i (s, t) =>
    { coef := (s.coef atoms.size).zipWith (· - ·) (t.coef atoms.size)
      mult := (Array.replicate m 0).set! i 1 : Row }
  let some mult := eliminate rows ((List.range atoms.size).map (· + 1)) | return none
  let mut l : List Ineq := []
  let mut pf := mkConst ``True.intro
  let v ← mkListLit (mkConst ``Nat) atoms.toList
  for i in (List.range m).reverse do
    if mult[i]! ≠ 0 then
      let c : Ineq := ⟨mult[i]!, ts[i]!.1, ts[i]!.2⟩
      let p := mkNatLE (mkApp2 (mkConst ``Term.eval) v (toExpr c.lhs)) (mkApp2 (mkConst ``Term.eval) v (toExpr c.rhs))
      pf := mkApp4 (mkConst ``And.intro) p (mkApp2 (mkConst ``Holds) v (toExpr l)) f.ineqs[i]!.1 pf
      l := c :: l
  return some (mkApp4 (mkConst ``contradiction) v (toExpr l) pf (← mkEqRefl (mkConst ``true)))

/-- A proof of `False`, with cases on the disjunctions. -/
partial def Facts.solve (f : Facts) : MetaM Expr := do
  if let some e ← refute f then return e
  match f.cases with
  | [] => throwError "nat_arith: no contradiction found"
  | h :: rest =>
    let t ← whnfR (← instantiateMVars (← inferType h))
    let (``Or, #[p, q]) := t.getAppFnArgs | throwError "nat_arith: not a disjunction"
    let f := { f with cases := rest }
    let side (p : Expr) : MetaM Expr := withLocalDeclD `h p fun x => do mkLambdaFVars #[x] (← (← f.addFact x).solve)
    return mkApp6 (mkConst ``Or.elim) p q (mkConst ``False) h (← side p) (← side q)

/-- Closes the goal by a contradiction in the hypotheses. -/
elab "nat_arith_core" : tactic => liftMetaTactic fun g => g.withContext do
  let mut f : Facts := {}
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if ← isProp d.type then f ← f.addFact d.toExpr
  let e ← instantiateMVars (← f.solve)
  let e ← if e.hasMVar then pure e else mkAuxTheorem (mkConst ``False) e (zetaDelta := true)
  g.assign (← mkFalseElim (← g.getType) e)
  return []

/-- **Linear arithmetic on `Nat`, without the axiom of choice.** -/
syntax "nat_arith" : tactic

macro_rules
  | `(tactic| nat_arith) => `(tactic|
    first
    | nat_arith_core
    | (refine le_of_false fun _ => ?_; nat_arith_core)
    | (refine lt_of_false fun _ => ?_; nat_arith_core)
    | (refine eq_of_false (fun _ => ?_) (fun _ => ?_) <;> nat_arith_core)
    | (refine And.intro ?_ ?_ <;> nat_arith)
    | (refine Iff.intro (fun _ => ?_) (fun _ => ?_) <;> nat_arith)
    | (refine of_false fun _ => ?_; nat_arith_core)
    | (intro _; nat_arith))

end Constructible.Arithmetic

namespace Constructible

/-- In this namespace `omega` is `nat_arith`. -/
scoped macro_rules
  | `(tactic| omega) => `(tactic| nat_arith)

end Constructible
