import Theoretical.Hierarchy.FixedMod.FixedModCountingModel

namespace NPOracle.PrimeModReadout

def expectedBit (p count : Nat) : Bool := count % p != 0

/-- These nonnegative counts reduce to 1 modulo a prime exactly when the
guessed Boolean reply agrees with the underlying nonzero residue. -/
def weight (p count : Nat) (guess : Bool) : Nat :=
  if guess then count ^ (p - 1) else 1 + (p - 1) * count ^ (p - 1)

noncomputable def aggregate {q : Nat} (p : Nat) (counts : Fin q → Nat) (out : Transcript q → Bool) : Nat :=
  ∑ guesses : Transcript q, if out guesses then ∏ i, weight p (counts i) (guesses i) else 0

abbrev Block (p : Nat) (w : Type) := Unit ⊕ (Fin (p - 1) × (Fin (p - 1) → w))

def blockVerify {p : Nat} {W : Type} (verify : W → Bool) (guess : Bool) : Block p W → Bool
  | .inl _ => !guess
  | .inr (tag, copies) => (!(guess) || decide (tag.val = 0)) && (List.ofFn copies).all verify

def flatVerify {p q : Nat} {W : Type} (verify : Fin q → W → Bool) (out : Transcript q → Bool)
    (proof : Transcript q × (Fin q → Block p W)) : Bool :=
  out proof.1 && (List.ofFn fun i => blockVerify (verify i) (proof.1 i) (proof.2 i)).all id

end NPOracle.PrimeModReadout
