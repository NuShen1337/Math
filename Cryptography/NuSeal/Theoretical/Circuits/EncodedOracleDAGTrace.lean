import Theoretical.Circuits.EncodedOracleDAGComposition

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Ordered transcript observations for concrete oracle DAGs

The observations integrate over the actual normalized finite execution space.
Real test extensionality here is mathematical; no computational security claim
is made about the tests. No unexecuted oracle outcome occurs in the observation.
-/
namespace NuSeal.EncodedOracleDAG
open KernelExecutionCore FiniteRealLaw

/-- The local rule quantifies exactly over the enabled finite outcome space. -/
theorem oracleStep_valid_iff {σ : Signature} (sem : Semantics σ) (price : σ.Op → Nat)
    {w : Nat} (op : σ.Op) (args : Fin (σ.inputArity op) → Fin w)
    (enable : Fin w) (a : Bits w) (cost : Nat)
    (post : Bits (w + σ.outputArity op) → Nat → Prop) :
    (if a enable then ∀ y : Bits (σ.outputArity op), post (Fin.append a y) (cost + price op)
      else post (Fin.append a (fun _ => false)) cost) ↔
      ∀ s : (oracleStep sem op args enable a).Space,
        post ((oracleStep sem op args enable a).output s)
          (cost + traceCost (fun e : Event σ => price e.1)
            ((oracleStep sem op args enable a).events s)) := by
  cases h : a enable
  · rw [oracleStep_disabled sem op args enable a h]
    simp [Execution.pure]
  · rw [oracleStep_enabled sem op args enable a h]
    simp [Execution.map, Execution.call]

namespace Program
variable {σ : Signature}

/-- A structural assertion about outputs and accumulated primitive cost.
Every enabled site's output is universally quantified, including zero-weight
outcomes. A disabled site has no oracle output quantifier and adds no cost. -/
def Valid (price : σ.Op → Nat) {n w : Nat} (p : Program σ n w) (x : Bits n)
    (post : Bits w → Nat → Prop) : Prop :=
  match p with
  | .inputs _ => post x 0
  | .const prev bit => prev.Valid price x (fun a cost => post (appendBit a bit) cost)
  | .nand prev left right =>
      prev.Valid price x (fun a cost => post (appendBit a (!(a left && a right))) cost)
  | .oracle prev op _args enable =>
      prev.Valid price x (fun a cost =>
        if a enable then ∀ y : Bits (σ.outputArity op), post (Fin.append a y) (cost + price op)
        else post (Fin.append a (fun _ => false)) cost)

/-- Exact correspondence with every path of the actual finite execution.
There is deliberately no positive-probability hypothesis. -/
theorem valid_iff (sem : Semantics σ) (price : σ.Op → Nat) {n w : Nat}
    (p : Program σ n w) (x : Bits n) (post : Bits w → Nat → Prop) :
    p.Valid price x post ↔ ∀ s : (p.execute sem x).Space,
      post ((p.execute sem x).output s)
        (traceCost (fun e : Event σ => price e.1) ((p.execute sem x).events s)) := by
  induction p with
  | inputs => simp [Valid, execute, Execution.pure]
  | const prev bit ih =>
      simpa only [Valid, execute, Execution.map] using
        ih (fun a cost => post (appendBit a bit) cost)
  | nand prev left right ih =>
      simpa only [Valid, execute, Execution.map] using
        ih (fun a cost => post (appendBit a (!(a left && a right))) cost)
  | oracle prev op args enable ih =>
      rw [Valid, ih]
      constructor
      · intro h s
        have hs := (oracleStep_valid_iff sem price op args enable _ _ post).mp (h s.1) s.2
        simpa only [execute, Execution.bind, traceCost_append] using hs
      · intro h s
        apply (oracleStep_valid_iff sem price op args enable _ _ post).mpr
        intro t
        simpa only [execute, Execution.bind, traceCost_append] using h ⟨s, t⟩

theorem Valid.mono (price : σ.Op → Nat) {n w : Nat} (p : Program σ n w)
    (x : Bits n) {post other : Bits w → Nat → Prop}
    (h : p.Valid price x post) (himp : ∀ a cost, post a cost → other a cost) :
    p.Valid price x other := by
  induction p with
  | inputs => exact himp _ _ h
  | const prev bit ih => exact ih h (fun _ _ => himp _ _)
  | nand prev left right ih => exact ih h (fun _ _ => himp _ _)
  | oracle prev op args enable ih =>
      apply ih h
      intro a cost ha
      cases he : a enable <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at ha ⊢
      · exact himp _ _ ha
      · intro y
        exact himp _ _ (ha y)

theorem valid_compose (price : σ.Op → Nat) {n w v : Nat}
    (p : Program σ n w) (q : Program σ w v) (x : Bits n)
    (post : Bits v → Nat → Prop) :
    (p.compose q).Valid price x post ↔
      p.Valid price x (fun a cp => q.Valid price a (fun b cq => post b (cp + cq))) := by
  induction q with
  | inputs => simp [compose, Valid]
  | const prev bit ih => simpa only [compose, Valid] using ih (fun a c => post (appendBit a bit) c)
  | nand prev left right ih =>
      simpa only [compose, Valid] using ih (fun a c => post (appendBit a (!(a left && a right))) c)
  | oracle prev op args enable ih =>
      simpa only [compose, Valid, Nat.add_assoc] using ih (fun a c =>
        if a enable then ∀ y : Bits (σ.outputArity op), post (Fin.append a y) (c + price op)
        else post (Fin.append a (fun _ => false)) c)

noncomputable def observe (sem : Semantics σ) {n w : Nat}
    (p : Program σ n w) (x : Bits n) (test : Bits w → List (Event σ) → ℝ) : ℝ :=
  (p.execute sem x).law.expect
    (fun s => test ((p.execute sem x).output s) ((p.execute sem x).events s))

@[simp] theorem observe_inputs (sem : Semantics σ) {n : Nat} (x : Bits n)
    (test : Bits n → List (Event σ) → ℝ) :
    (inputs n).observe sem x test = test x [] := by
  simp [observe, execute, Execution.pure]

@[simp] theorem observe_const (sem : Semantics σ) {n w : Nat}
    (p : Program σ n w) (x : Bits n) (bit : Bool)
    (test : Bits (w + 1) → List (Event σ) → ℝ) :
    (const p bit).observe sem x test =
      p.observe sem x (fun a es => test (appendBit a bit) es) := rfl

@[simp] theorem observe_nand (sem : Semantics σ) {n w : Nat}
    (p : Program σ n w) (x : Bits n) (left right : Fin w)
    (test : Bits (w + 1) → List (Event σ) → ℝ) :
    (nand p left right).observe sem x test =
      p.observe sem x (fun a es => test (appendBit a (!(a left && a right))) es) := rfl

@[simp] theorem observe_oracle (sem : Semantics σ) {n w : Nat}
    (p : Program σ n w) (x : Bits n) (op : σ.Op)
    (args : Fin (σ.inputArity op) → Fin w) (enable : Fin w)
    (test : Bits (w + σ.outputArity op) → List (Event σ) → ℝ) :
    (oracle p op args enable).observe sem x test =
      p.observe sem x (fun a es =>
        if a enable then (sem op (fun i => a (args i))).expect
          (fun b => test (Fin.append a b) (es ++ [⟨op, fun i => a (args i)⟩]))
        else test (Fin.append a (fun _ => false)) es) := by
  simp only [observe, execute, Execution.bind, expect_sigmaLaw]
  apply expect_congr
  intro s
  cases h : (p.execute sem x).output s enable
  · rw [oracleStep_disabled sem op args enable _ h]
    simp [Execution.pure]
  · rw [oracleStep_enabled sem op args enable _ h]
    simp [Execution.map, Execution.call]

theorem observe_congr (sem : Semantics σ) {n w : Nat}
    (p : Program σ n w) (x : Bits n)
    {test other : Bits w → List (Event σ) → ℝ}
    (h : ∀ a es, test a es = other a es) :
    p.observe sem x test = p.observe sem x other := by
  apply expect_congr
  intro s
  exact h _ _

/-- Full output and chronological transcript observations of sequential syntax.
Both selected executions retain their own actual argument lists. -/
theorem observe_compose (sem : Semantics σ) {n w v : Nat}
    (p : Program σ n w) (q : Program σ w v) (x : Bits n)
    (test : Bits v → List (Event σ) → ℝ) :
    (p.compose q).observe sem x test =
      p.observe sem x (fun a ep =>
        q.observe sem a (fun b eq => test b (ep ++ eq))) := by
  induction q with
  | inputs => simp [compose]
  | const prev bit ih =>
      simp only [compose, observe_const, ih]
  | nand prev left right ih =>
      simp only [compose, observe_nand, ih]
  | oracle prev op args enable ih =>
      simp only [compose, observe_oracle, ih]
      apply observe_congr
      intro a ep
      apply observe_congr
      intro b eq
      cases h : b enable <;> simp [List.append_assoc]

end Program

namespace Circuit
variable {σ : Signature} {n m : Nat}

def Valid (price : σ.Op → Nat) (c : Circuit σ n m) (x : Bits n)
    (post : Bits m → Nat → Prop) : Prop :=
  c.program.Valid price x (fun a cost => post (fun i => a (c.output i)) cost)

theorem valid_iff (sem : Semantics σ) (price : σ.Op → Nat)
    (c : Circuit σ n m) (x : Bits n) (post : Bits m → Nat → Prop) :
    c.Valid price x post ↔ ∀ s : (c.execute sem x).Space,
      post ((c.execute sem x).output s)
        (traceCost (fun e : Event σ => price e.1) ((c.execute sem x).events s)) :=
  c.program.valid_iff sem price x (fun a cost => post (fun i => a (c.output i)) cost)

def ExactCost (price : σ.Op → Nat) (c : Circuit σ n m) (x : Bits n) (cost : Nat) : Prop :=
  c.Valid price x (fun _ actual => actual = cost)

theorem ExactCost.sound (sem : Semantics σ) (price : σ.Op → Nat)
    (c : Circuit σ n m) (x : Bits n) (cost : Nat)
    (h : c.ExactCost price x cost) (s : (c.execute sem x).Space) :
    traceCost (fun e : Event σ => price e.1) ((c.execute sem x).events s) = cost :=
  (c.valid_iff sem price x _).mp h s

end Circuit
end NuSeal.EncodedOracleDAG
