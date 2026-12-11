import Theoretical.Hierarchy.Field.ResidueRoundBatch
import Theoretical.Hierarchy.Advice.UniformParityCheckModel

namespace NPOracle.RawParityWitnessVerifierTM.UniformCheck

open BinaryResidue LocalArithmetization BinarySumCheckField
  BitEmit SATQueryCertificate

open BinaryResidue.Uniform

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

variable {A : Type} {s w : A → List Bool} {n : A → Nat}

variable {r d h : A → Nat}

theorem flatten (hd : Counts s d) (hh : Counts s h)
    (f : ∀ a, Fin (r a) → Fin (d a) → Fin (h a) → List Bool)
    (hf : Writes (rowInput (rowInput (rowInput s r) (fun z => d z.1)) (fun z => h z.1.1))
      (fun z => f z.1.1.1 z.1.1.2 z.1.2 z.2)) :
    Writes (rowInput s (fun a => r a * d a * h a)) (fun z =>
      let p := finProdFinEquiv.symm z.2
      let ij := finProdFinEquiv.symm p.1
      f z.1 ij.1 ij.2 p.2) := by
  let m := fun a => r a * d a * h a
  let p := fun z : Rows m => finProdFinEquiv.symm z.2
  let ij := fun z => finProdFinEquiv.symm (p z).1
  have slot := Counts.column s m
  have block := slot.div (hh.row m)
  have k := slot.mod (hh.row m)
  have i := block.div (hd.row m)
  have j := block.mod (hd.row m)
  exact hf.pull (fun z : Rows m => ⟨⟨⟨z.1,(ij z).1⟩,(ij z).2⟩,(p z).2⟩)
    (k.unary.append (j.unary.append (i.unary.append ((Writes.input s).row m))))

theorem unpack_bits (hd : Counts s d) (hh : Counts s h)
    (replies : ∀ a, Transcript (r a * d a * h a))
    (ha : Writes s (fun a => List.ofFn (replies a))) :
    Writes (rowInput (rowInput s r) (fun z => d z.1))
      (fun z => List.ofFn (fun k : Fin (h z.1.1) =>
        replies z.1.1 (finProdFinEquiv (finProdFinEquiv (z.1.2,z.2),k)))) := by
  let u := fun z : Rows r => d z.1
  let v := fun z : Rows u => h z.1.1
  apply Writes.digits ((hh.row r).row u)
  have i := (Counts.column s r).row u
  have j := Counts.column (rowInput s r) u
  have k := Counts.column (rowInput (rowInput s r) u) v
  have block := j.add (((hd.row r).row u).mul i)
  have index := k.add ((((hh.row r).row u).row v).mul (block.row v))
  exact Tests.digit (f := fun z : Rows v => replies z.1.1.1) (((ha.row r).row u).row v)
    (fun z => finProdFinEquiv (finProdFinEquiv (z.1.1.2,z.1.2),z.2)) index

end NPOracle.RawParityWitnessVerifierTM.UniformCheck
