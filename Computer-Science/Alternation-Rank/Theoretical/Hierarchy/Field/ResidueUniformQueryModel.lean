import Theoretical.Machines.BitOracle.BitWriterIndexModel
import Theoretical.Hierarchy.Field.ResidueUniformModel
import Theoretical.Hierarchy.Field.RawResidueQueryModel

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

open LocalArithmetization LocalArithmetization.CoordinateCircuit ThresholdEncoding

variable {A : Type} {s : A → List Bool} {h : A → Nat}

/-- Indexed access to the fixed prefix, in the same order as the input wires. -/
structure Prefix (s : A → List Bool) (history : ∀ a, List (Coefficients (h a))) : Prop where
  length : Counts s (fun a => (history a).length)
  read : Writes (rowInput s (fun a => (history a).length)) (fun z => coeffs ((history z.1).get z.2))

/-- The interface for an arity-bounded constraint table. Reading a slot
beyond the arity returns the default wire address zero. -/
structure Readable (s : A → List Bool) (c : A → Constraint) : Prop where
  arity : Counts s (fun a => (c a).arity)
  wire : ∀ i : Nat, Counts s (fun a => if z : i < (c a).arity then (c a).wire ⟨i,z⟩ else 0)
  valid : ∀ b : Nat → Bool, Tests s (fun a => (c a).valid (fun i => b i.val))

structure GateRows (s : A → List Bool) (cs : A → List Constraint) : Prop where
  length : Counts s (fun a => (cs a).length)
  bound : ∀ a, ∀ c ∈ cs a, c.arity ≤ 3
  read : Readable (rowInput s (fun a => (cs a).length)) (fun z => (cs z.1).get z.2)

end NPOracle.BinaryResidue.Uniform
