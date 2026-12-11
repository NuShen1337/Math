import Theoretical.Transfer.Quantum.QuantumOracleBackend
import Theoretical.Encryption.WrapperResources

/-!
# Literal code and circuit resources for finite quantum instruments

Resources are derived from the actual closed code, wire operands, memory sizes,
and output selection. Unary self-delimiting operands deliberately give a coarse
polynomial bound and charge every nonuniform literal/advice bit. The clock is
in the finite gate/measurement/classical-control circuit model of the original
attack definition, not the running time of the exponential amplitude simulator.
There is no claim of uniform generation of the index-dependent circuit family.
-/
namespace NuSeal.QuantumOracleBackend
open EncodedOracleDAG WrapperResources
open scoped BigOperators

def encodeNat (n : Nat) : List Bool := List.replicate n true ++ [false]
def encodeData (xs : List Nat) : List Bool := xs.flatMap encodeNat
def dataBits (xs : List Nat) : Nat := (xs.map (fun n => n + 1)).sum

@[simp] theorem length_encodeData (xs : List Nat) : (encodeData xs).length = dataBits xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encodeData, encodeNat, dataBits, Nat.add_assoc]; omega

@[simp] theorem dataBits_nil : dataBits [] = 0 := rfl
@[simp] theorem dataBits_cons (x : Nat) (xs : List Nat) :
    dataBits (x :: xs) = x + 1 + dataBits xs := rfl
@[simp] theorem dataBits_append (xs ys : List Nat) :
    dataBits (xs ++ ys) = dataBits xs + dataBits ys := by simp [dataBits]

theorem dataBits_ofFn_le {n m : Nat} (f : Fin n → Fin m) :
    dataBits (List.ofFn (fun i => (f i).val)) ≤ n * m := by
  simp only [dataBits, List.map_ofFn, List.sum_ofFn]
  calc
    (∑ i : Fin n, ((f i).val + 1)) ≤ ∑ _ : Fin n, m := by
      apply Finset.sum_le_sum
      intro i _
      exact (f i).isLt
    _ = n * m := by simp

def Gate.data {q : Nat} : Gate q → List Nat
  | .x i => [0, i.val]
  | .h i => [1, i.val]
  | .t i => [2, i.val]
  | .cnot control target _ => [3, control.val, target.val]

theorem Gate.dataBits_le {q : Nat} (g : Gate q) : dataBits g.data ≤ 2 * q + 6 := by
  cases g <;> simp only [data, dataBits_cons, dataBits_nil] <;> omega

def Guard.data {c : Nat} : Guard c → List Nat
  | .always => [0]
  | .bit i => [1, i.val]

theorem Guard.dataBits_le {c : Nat} (g : Guard c) : dataBits g.data ≤ c + 2 := by
  cases g <;> simp only [data, dataBits_cons, dataBits_nil] <;> omega

def Operation.data {c q : Nat} : Operation c q → List Nat
  | .gate g => 0 :: g.data
  | .measure i dst => [1, i.val, dst.val]
  | .nand l r dst => [2, l.val, r.val, dst.val]
  | .set dst b => [3, dst.val, if b then 1 else 0]

theorem Operation.dataBits_le {c q : Nat} (op : Operation c q) :
    dataBits op.data ≤ 3 * c + 2 * q + 8 := by
  cases op with
  | gate g => have h := g.dataBits_le; simp only [data, dataBits_cons]; omega
  | measure i dst => simp only [data, dataBits_cons, dataBits_nil]; omega
  | nand l r dst => simp only [data, dataBits_cons, dataBits_nil]; omega
  | set dst b => cases b <;> simp [data, dataBits] <;> omega

def Instruction.data {c q : Nat} (i : Instruction c q) : List Nat :=
  i.guard.data ++ i.operation.data

theorem Instruction.dataBits_le {c q : Nat} (i : Instruction c q) :
    dataBits i.data ≤ 4 * c + 2 * q + 10 := by
  have hg := i.guard.dataBits_le
  have ho := i.operation.dataBits_le
  simp only [data, dataBits_append]
  omega

def Code.data {c q : Nat} : Code c q → List Nat
  | .nil => [0]
  | .cons i p => 1 :: (i.data ++ p.data)

theorem Code.dataBits_le {c q : Nat} (p : Code c q) :
    dataBits p.data ≤ 1 + p.length * (4 * c + 2 * q + 12) := by
  induction p with
  | nil => simp [data, length]
  | cons i p ih =>
      have hi := i.dataBits_le
      simp only [data, dataBits_cons, dataBits_append, length, Nat.add_mul, Nat.one_mul]
      omega

/-- Canonical finite code data, including every private size and output wire. -/
def Primitive.data {a b : Nat} (p : Primitive a b) : List Nat :=
  [a, b, p.classicalPrivate, p.quantumExtra] ++ p.code.data ++
    List.ofFn (fun i => (p.output i).val)

def Primitive.literal {a b : Nat} (p : Primitive a b) : List Bool := encodeData p.data

theorem Primitive.literal_length_le {a b : Nat} (p : Primitive a b) :
    p.literal.length ≤ a + b + p.classicalPrivate + p.quantumExtra + 5 +
      p.code.length * (4 * (a + p.classicalPrivate) + 2 * p.quantumExtra + 12) +
      b * (a + p.classicalPrivate) := by
  have hc := p.code.dataBits_le
  have ho := dataBits_ofFn_le p.output
  simp only [literal, length_encodeData, data, dataBits_append,
    dataBits_cons, dataBits_nil]
  omega

/-- Input/zero initialization, one guard and operation per instruction, output
readout and private-register discard. Literal loading is charged separately. -/
def Primitive.circuitClock {a b : Nat} (p : Primitive a b) : Nat :=
  a + p.classicalPrivate + (p.quantumExtra + 1) + 2 * p.code.length +
    b + (p.quantumExtra + 1)

def Primitive.measuredResource {a b : Nat} (p : Primitive a b) : Nat :=
  a + b + p.classicalPrivate + (p.quantumExtra + 1) +
    p.circuitClock + p.literal.length

abbrev Family (inputs outputs : Nat → Nat) := ∀ N, Primitive (inputs N) (outputs N)

/-- One fixed polynomial covers every family index and all code/advice bits. -/
def PolynomialFamily {inputs outputs : Nat → Nat} (f : Family inputs outputs) : Prop :=
  PolynomiallyBounded (fun N => (f N).measuredResource)

theorem polynomialFamily_of_dimensions {inputs outputs : Nat → Nat}
    (f : Family inputs outputs)
    (hi : PolynomiallyBounded inputs) (ho : PolynomiallyBounded outputs)
    (hc : PolynomiallyBounded (fun N => (f N).classicalPrivate))
    (hq : PolynomiallyBounded (fun N => (f N).quantumExtra))
    (hl : PolynomiallyBounded (fun N => (f N).code.length)) : PolynomialFamily f := by
  have hq1 := polynomiallyBounded_add hq (polynomiallyBounded_const 1)
  have hic := polynomiallyBounded_add hi hc
  have hg := polynomiallyBounded_mul (polynomiallyBounded_const 2) hl
  have hclock := polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add
      (polynomiallyBounded_add hic hq1) hg) ho) hq1
  have hop := polynomiallyBounded_add
    (polynomiallyBounded_add
      (polynomiallyBounded_mul (polynomiallyBounded_const 4) hic)
      (polynomiallyBounded_mul (polynomiallyBounded_const 2) hq))
    (polynomiallyBounded_const 12)
  have hhead := polynomiallyBounded_add
    (polynomiallyBounded_add
      (polynomiallyBounded_add (polynomiallyBounded_add hi ho) hc) hq)
    (polynomiallyBounded_const 5)
  have hdata := polynomiallyBounded_add
    (polynomiallyBounded_add hhead (polynomiallyBounded_mul hl hop))
    (polynomiallyBounded_mul ho hic)
  have hlit : PolynomiallyBounded (fun N => (f N).literal.length) :=
    polynomiallyBounded_of_le hdata (fun N => (f N).literal_length_le)
  exact polynomiallyBounded_add
    (polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_add (polynomiallyBounded_add hi ho) hc) hq1) hclock) hlit

/-- Admissible laws come from real finite gate programs. This is a nonuniform
classical-advice circuit class, not admission of arbitrary finite kernels. -/
def NonuniformPolynomialLaw {inputs outputs : Nat → Nat}
    (law : ∀ N, Bits (inputs N) → FiniteRealLaw (Bits (outputs N))) : Prop :=
  ∃ f : Family inputs outputs, PolynomialFamily f ∧ ∀ N x, (f N).law x = law N x

end NuSeal.QuantumOracleBackend
