import Paper.NegativeRawModel

namespace NPOracle.NegativeRaw

open BinaryResidue BitEmit

def arity (w : List Bool) := (indexOnes.apply false w).length

def D0 : NegativeSharp.Output where
  width := arity
  eval w x := rawParityWitness w (fun i => (List.ofFn x)[i.val]?.getD false)

def pulse {n : Nat} (f : UnboundedFormula (Fin n)) : UnboundedFormula (Fin (n+2)) :=
  ((f.renameInputs (fun i => i.castAdd 2)).both (.neg (.input ((0 : Fin 2).natAdd n)))).both
    (.input ((1 : Fin 2).natAdd n))

def encodePulse {n : Nat} (f : UnboundedFormula (Fin n)) :=
  encodeParityCircuit ⟨n+2,BooleanCircuit.ofFormula (pulse f)⟩

end NPOracle.NegativeRaw
