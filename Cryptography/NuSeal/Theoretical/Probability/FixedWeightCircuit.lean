import Theoretical.Probability.FixedWeightCircuitStep

/-! Sequential polynomial NAND unranking. The dynamic branch updates two
fixed-width registers, then runs one shared continuation. -/
set_option maxHeartbeats 4000000
namespace NuSeal.FixedWeightCircuit
open NandArithmetic InnerMatrixScheme

/-- Prepend a computed bit to a computed vector, with no added gates. -/
def consCircuit {n k : Nat} (head : Circuit n 1) (tail : Circuit n k) : Circuit n (k+1) :=
  (head.fanout tail).mapOutput
    (Fin.cases ((0 : Fin 1).castAdd k) (fun i => i.natAdd 1))

@[simp] theorem consCircuit_gates {n k : Nat} (head : Circuit n 1) (tail : Circuit n k) :
    (consCircuit head tail).gates = head.gates + tail.gates := by simp [consCircuit]
@[simp] theorem consCircuit_eval {n k : Nat} (head : Circuit n 1) (tail : Circuit n k)
    (x : Fin n → Bool) :
    (consCircuit head tail).eval x = Fin.cases (head.eval x 0) (tail.eval x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [consCircuit]

/-- Preserve the step's output bit, and execute the continuation on its registers. -/
def keepHead {s k : Nat} (tail : Circuit s k) : Circuit (1+s) (k+1) :=
  consCircuit (Circuit.select (fun _ : Fin 1 => (0 : Fin 1).castAdd s))
    (tail.relabel (fun i => i.natAdd 1))
@[simp] theorem keepHead_gates {s k : Nat} (tail : Circuit s k) :
    (keepHead tail).gates = tail.gates := by simp [keepHead]
@[simp] theorem keepHead_eval {s k : Nat} (tail : Circuit s k) (b : Fin 1 → Bool)
    (x : Fin s → Bool) :
    (keepHead tail).eval (Fin.append b x) = Fin.cases (b 0) (tail.eval x) := by
  simp [keepHead, Function.comp_def]

/-- All branches share one recursive continuation. No tree of ranks is compiled. -/
def unrankCircuit (M : Nat) : (k : Nat) → Circuit (stateSize M) k
  | 0 => Circuit.select Fin.elim0
  | k+1 => (step M k).comp (keepHead (unrankCircuit M k))

@[simp] theorem unrankCircuit_gates (M k : Nat) :
    (unrankCircuit M k).gates = k * stepBudget M := by
  induction k with
  | zero => simp [unrankCircuit]
  | succ k ih => simp [unrankCircuit, ih]; ring

/-- The original recursive algorithm expressed by its Boolean branch predicate. -/
theorem unrank_step (k h r : Nat) :
    unrank (k+1) h r = Fin.cases (takeOne k h r)
      (unrank k (if takeOne k h r then h-1 else h)
        (if takeOne k h r then r-k.choose h else r)) := by
  by_cases hz : h = 0
  · subst h
    simp [unrank, takeOne]
  · by_cases hr : r < k.choose h
    · have hn : ¬ k.choose h ≤ r := by omega
      simp [unrank, takeOne, hz, hr, hn]
    · have hn : k.choose h ≤ r := by omega
      simp [unrank, takeOne, hz, hr, hn]

/-- Exact refinement on every rank word and every weight up to the public bound.
Valid combinatorial ranks are not required for this stronger functional theorem. -/
theorem unrankCircuit_eval (M k : Nat) (hk : k ≤ M)
    (r h : Fin (width M) → Bool) (hh : wordValue h ≤ M) :
    (unrankCircuit M k).eval (state r h) = unrank k (wordValue h) (wordValue r) := by
  induction k generalizing r h with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    rw [unrankCircuit, Circuit.eval_comp, step_eval M k (by omega) r h hh, keepHead_eval]
    have hnext : wordValue ((nextWeight M k).eval (state r h)) ≤ M := by
      rw [nextWeight_value M k (by omega) r h hh]
      split <;> omega
    rw [ih (by omega) _ _ hnext,
      nextRank_value M k (by omega) r h hh,
      nextWeight_value M k (by omega) r h hh, unrank_step]

/-- Explicit cubic gate budget after fixing the full output length. -/
theorem unrankCircuit_gates_polynomial (M : Nat) :
    (unrankCircuit M M).gates =
      M * (192 * (M+1)^2 + 256 * (M+1) + 26) := by
  rw [unrankCircuit_gates]
  simp only [stepBudget, lookupBudget]
  ring

end NuSeal.FixedWeightCircuit
