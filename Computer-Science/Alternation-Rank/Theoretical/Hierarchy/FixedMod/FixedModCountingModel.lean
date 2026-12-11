import Theoretical.Witness.ProbabilityModel

namespace NPOracle.FixedModCounting

noncomputable def nonzeroMod {Witness : Type} [Fintype Witness]
    (modulus : Nat) (verify : Witness → Bool) : Bool :=
  (eventCount Witness (fun w => verify w = true) % modulus) != 0

def scaledVerifier {Witness : Type} (copies : Nat) (verify : Witness → Bool)
    (w : Fin copies × Witness) : Bool := verify w.2

def offset (modulus : Nat) (residue : Fin modulus) : Nat := (modulus - residue.val) % modulus

def shiftedVerifier {Witness : Type} {modulus : Nat} (verify : Witness → Bool)
    (residue : Fin modulus) : Witness ⊕ Fin modulus → Bool
  | .inl w => verify w
  | .inr i => decide (i.val < offset modulus residue)

def readResidue {modulus : Nat} (answers : Fin modulus → Bool) : Option (Fin modulus) :=
  (List.finRange modulus).find? (fun r => !answers r)

end NPOracle.FixedModCounting
