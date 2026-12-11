import Theoretical.Hierarchy.Advice.AdaptiveParityFlattenModel

namespace NPOracle.AdaptiveParityFlatten

abbrev BitPosition {q : Nat} (width : Fin q → Nat) := Fin q ⊕ (Σ i : Fin q, Option (Fin (width i)))

def decode {q : Nat} {width : Fin q → Nat} (bits : BitPosition width → Bool) : Transcript q × BlockWitnesses width :=
  (fun i => bits (.inl i), fun i => (bits (.inr ⟨i, none⟩), fun j => bits (.inr ⟨i, some j⟩)))

def encode {q : Nat} {width : Fin q → Nat} (parts : Transcript q × BlockWitnesses width) : BitPosition width → Bool
  | .inl i => parts.1 i
  | .inr ⟨i, none⟩ => (parts.2 i).1
  | .inr ⟨i, some j⟩ => (parts.2 i).2 j

def blockCheck {n : Nat} (accepts : Transcript n → Bool) (guess : Bool) (witness : Bool × Transcript n) : Bool :=
  if witness.1 then accepts witness.2 else !guess && (List.ofFn witness.2).all (!·)

def checkBits {q : Nat} {width : Fin q → Nat} (program : Program q width) (bits : BitPosition width → Bool) : Bool :=
  let (guesses, blocks) := decode bits
  program.output guesses && (List.ofFn fun i => blockCheck (program.accepts i (past guesses i)) (guesses i) (blocks i)).all id

end NPOracle.AdaptiveParityFlatten
