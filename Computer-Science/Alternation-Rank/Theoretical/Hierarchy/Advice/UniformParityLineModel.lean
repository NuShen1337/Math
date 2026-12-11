import Theoretical.Hierarchy.Advice.RawParityConstructedAffineModel
import Theoretical.Hierarchy.Field.ResidueUniformQueryModel

namespace NPOracle.RawParityWitnessVerifierTM.UniformLine

open BinaryResidue BinaryResidue.Uniform BitEmit SATQueryCertificate
  LocalArithmetization LocalArithmetization.BinarySumCheckField

def modulus (n : Nat) : Coefficients (selectedParityFieldWidth n) :=
  (selectedParityModulus n).getD (fun _ => 0)

def coins (n : Nat) := n * selectedParityFieldWidth n
def slots (n : Nat) := (degreeBound (parityConstraints n) + 1) * selectedParityFieldWidth n

def direction (n : Nat) : Transcript (coins n) ≃ (Fin n → Coefficients (selectedParityFieldWidth n)) where
  toFun bits j := (vectorCode _).symm (fun i => bits (finProdFinEquiv (j,i)))
  invFun d i := vectorCode _ (d (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  left_inv bits := by
    funext i
    simp
    exact congrArg bits (finProdFinEquiv.apply_symm_apply i)
  right_inv d := by
    funext j
    apply (vectorCode _).injective
    simp

def query (n : Nat) (x : Transcript n) (bits : Transcript (coins n)) (i : Fin (slots n)) :=
  parityAffineQueries n (modulus n) (selectedParityNodes n) x (direction n bits) i

def output (n : Nat) (answers : Transcript (slots n)) :=
  parityAffineOutput n (modulus n) (selectedParityNodes n) answers

abbrev Samples := Σ w : List Bool, Transcript (coins w.length)
abbrev Answers := Σ w : List Bool, Transcript (slots w.length)

def seed (a : Samples) := frame a.1 (List.ofFn a.2)
def reply (a : Answers) := frame a.1 (List.ofFn a.2)
def count (a : Samples) := slots a.1.length

/-- Uniform bit machines for the two size functions, indexed query, and
postprocessing of the complete answer vector. -/
def Timed : Prop :=
  Counts (id : List Bool → List Bool) (fun w => coins w.length) ∧
  Counts (id : List Bool → List Bool) (fun w => slots w.length) ∧
  Writes (rowInput seed count) (fun z => query z.1.1.length z.1.1.get z.1.2 z.2) ∧
  Tests reply (fun z => output z.1.length z.2)

end NPOracle.RawParityWitnessVerifierTM.UniformLine
