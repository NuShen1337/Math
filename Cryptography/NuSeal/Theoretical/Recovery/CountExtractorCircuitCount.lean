import Theoretical.Circuits.NandMultiply
import Theoretical.Probability.FixedKeyConcentration

/-!
# Exact population counts from raw sample wires

The only distinguished input is a zero wire. Every sample wire is arbitrary,
and no true pin is supplied. Each recursive stage retains the previous count
once and adds the next raw bit with a full-width ripple adder. The growing
output width retains every carry, so the semantics are exact natural numbers.
-/
namespace NuSeal.NandArithmetic

/-- Count arbitrary selected input bits. The zero wire is shared throughout. -/
def Circuit.countWord {m : Nat} (zero : Fin m) :
    {n : Nat} → (Fin n → Fin m) → Circuit m (n + 1)
  | 0, _ => select (fun _ => zero)
  | n + 1, xs =>
    let previous := countWord zero (fun i : Fin n => xs i.succ)
    let padding := select (Fin.append (fun _ : Fin (n + 1) => zero)
      (fun _ : Fin 1 => xs 0))
    (previous.fanout padding).comp (adder (n + 1))

/-- Exact count semantics for every input, including all-false, all-true and
empty sample bundles. Only the designated zero pin is constrained. -/
theorem Circuit.countWord_value {m n : Nat} (zero : Fin m) (xs : Fin n → Fin m)
    (x : Fin m → Bool) (hz : x zero = false) :
    wordValue ((countWord zero xs).eval x) = ∑ i, bitValue (x (xs i)) := by
  induction n with
  | zero =>
    have h : (countWord zero xs).eval x = fun _ => false := by
      funext i
      simpa [countWord, Function.comp_def] using hz
    rw [h, wordValue_zero]
    simp
  | succ n ih =>
    simp only [countWord, eval_comp, eval_fanout, eval_select]
    have hpadding : x ∘ Fin.append (fun _ : Fin (n + 1) => zero)
        (fun _ : Fin 1 => xs 0) =
        Fin.append (fun _ : Fin (n + 1) => false) (fun _ : Fin 1 => x (xs 0)) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [hz]
    rw [hpadding]
    change wordValue ((adder (n + 1)).eval
      (adderInputs ((countWord zero (fun i : Fin n => xs i.succ)).eval x)
        (fun _ => false) (x (xs 0)))) = _
    rw [adder_value, wordValue_zero, ih, Fin.sum_univ_succ]
    omega

/-- A division-free exact gate count. In particular the DAG is quadratic in
the sample count, rather than a truth table over all sample assignments. -/
theorem Circuit.gates_countWord_exact {m n : Nat} (zero : Fin m)
    (xs : Fin n → Fin m) :
    2 * (countWord zero xs).gates = 19 * n * (n + 1) := by
  induction n with
  | zero => simp [countWord]
  | succ n ih =>
    simp only [countWord, gates_comp, gates_fanout, gates_select, gates_adder]
    have h := ih (fun i : Fin n => xs i.succ)
    nlinarith

theorem Circuit.gates_countWord {m n : Nat} (zero : Fin m)
    (xs : Fin n → Fin m) :
    (countWord zero xs).gates ≤ 19 * n * (n + 1) := by
  have h := gates_countWord_exact zero xs
  omega

/-- The natural numerical interpretation agrees with the extractor's actual
integer acceptance count, without assuming a sampling law. -/
theorem Circuit.countWord_acceptanceCount {m n : Nat} (zero : Fin m)
    (xs : Fin n → Fin m) (x : Fin m → Bool) (hz : x zero = false) :
    (wordValue ((countWord zero xs).eval x) : Int) =
      NuSeal.acceptanceCount (fun i => x (xs i)) := by
  rw [countWord_value zero xs x hz]
  simp [NuSeal.acceptanceCount, bitValue]

end NuSeal.NandArithmetic
