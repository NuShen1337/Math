import Theoretical.Circuits.KERelationCircuitMod

/-!
# Shared NAND arithmetic for the compiler's constant row shears

Each row coefficient is a constant polynomial. Thus every scalar coefficient
is updated by `a + c*b mod q`. The circuit below computes the full product and
sum before reduction; it never silently truncates an overflowing intermediate.
-/
namespace NuSeal.CompilerCompCircuit
open NandArithmetic

/-- Zero-extend a word, without changing or copying its NAND program. -/
def extendWord {m r : Nat} (zero : Fin m) (a : Circuit m r) (s : Nat) :
    Circuit m (r+s) :=
  a.fanout (Circuit.select (fun _ : Fin s => zero))

@[simp] theorem extendWord_gates {m r : Nat} (zero : Fin m) (a : Circuit m r) (s : Nat) :
    (extendWord zero a s).gates = a.gates := by simp [extendWord]

theorem extendWord_value {m r : Nat} (zero : Fin m) (a : Circuit m r) (s : Nat)
    (x : Fin m → Bool) (hz : x zero = false) :
    wordValue ((extendWord zero a s).eval x) = wordValue (a.eval x) := by
  simp [extendWord, hz, Function.comp_def, wordValue_append_numeric]

/-- Full multiplication of two word circuits, each appended exactly once. -/
def multiplyWords {m r s : Nat} (zero : Fin m) (a : Circuit m r) (b : Circuit m s) :
    Circuit m (r+s) :=
  (a.fanout (b.fanout (Circuit.select (fun _ : Fin 1 => zero)))).comp
    (Circuit.multiply r s)

theorem multiplyWords_value {m r s : Nat} (zero : Fin m)
    (a : Circuit m r) (b : Circuit m s) (x : Fin m → Bool) (hz : x zero = false) :
    wordValue ((multiplyWords zero a b).eval x) = wordValue (a.eval x) * wordValue (b.eval x) := by
  simp only [multiplyWords, Circuit.eval_comp, Circuit.eval_fanout,
    Circuit.eval_select, Function.comp_def, hz]
  exact Circuit.multiply_value r s (a.eval x) (b.eval x)

theorem multiplyWords_gates_le {m r s : Nat} (zero : Fin m)
    (a : Circuit m r) (b : Circuit m s) :
    (multiplyWords zero a b).gates ≤ a.gates + b.gates + 21*s*(r+s+1) := by
  simp only [multiplyWords, Circuit.gates_comp, Circuit.gates_fanout, Circuit.gates_select]
  have h := Circuit.gates_multiply r s
  omega

/-- Carry-preserving addition, rather than fixed-width wrapped addition. -/
def addFull {m r : Nat} (zero : Fin m) (a b : Circuit m r) : Circuit m (r+1) :=
  (a.fanout (b.fanout (Circuit.select (fun _ : Fin 1 => zero)))).comp (Circuit.adder r)

@[simp] theorem addFull_gates {m r : Nat} (zero : Fin m) (a b : Circuit m r) :
    (addFull zero a b).gates = a.gates + b.gates + 19*r := by simp [addFull]

theorem addFull_value {m r : Nat} (zero : Fin m) (a b : Circuit m r)
    (x : Fin m → Bool) (hz : x zero = false) :
    wordValue ((addFull zero a b).eval x) = wordValue (a.eval x) + wordValue (b.eval x) := by
  simp only [addFull, Circuit.eval_comp, Circuit.eval_fanout, Circuit.eval_select,
    Function.comp_def, hz]
  change wordValue ((Circuit.adder r).eval (adderInputs (a.eval x) (b.eval x) false)) = _
  rw [Circuit.adder_value]
  simp [bitValue]

/-- One actual coefficient update. Input words have `w+1` bits and the returned
canonical residue has the same width. All input bit patterns are accepted. -/
def affineMod {m : Nat} (zero one : Fin m) (w q : Nat)
    (a c b : Circuit m (w+1)) : Circuit m (w+1) :=
  Circuit.modWord one
    (addFull zero (extendWord zero a (w+1)) (multiplyWords zero c b)) w q

theorem affineMod_value {m : Nat} (zero one : Fin m) (w q : Nat)
    (a c b : Circuit m (w+1)) (x : Fin m → Bool)
    (hz : x zero = false) (ho : x one = true) (hq : 0 < q) (hfit : q ≤ 2^w) :
    wordValue ((affineMod zero one w q a c b).eval x) =
      (wordValue (a.eval x) + wordValue (c.eval x) * wordValue (b.eval x)) % q := by
  rw [affineMod, Circuit.modWord_value _ _ _ _ _ ho hq hfit,
    addFull_value _ _ _ _ hz, extendWord_value _ _ _ _ hz,
    multiplyWords_value _ _ _ _ hz]

/-- Explicit quadratic arithmetic budget for one coefficient update. -/
def affineGateBound (w : Nat) : Nat :=
  21*(w+1)*((w+1)+(w+1)+1) + 19*((w+1)+(w+1)) +
    1 + ((w+1)+(w+1)+1)*(48*(w+1)+2)

theorem affineMod_gates_le {m : Nat} (zero one : Fin m) (w q : Nat)
    (a c b : Circuit m (w+1)) :
    (affineMod zero one w q a c b).gates ≤
      a.gates + c.gates + b.gates + affineGateBound w := by
  simp only [affineMod, Circuit.gates_modWord, addFull_gates, extendWord_gates]
  have h := multiplyWords_gates_le zero c b
  unfold affineGateBound
  omega

end NuSeal.CompilerCompCircuit
