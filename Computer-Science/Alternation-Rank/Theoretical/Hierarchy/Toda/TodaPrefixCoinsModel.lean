import Theoretical.Hierarchy.Toda.TodaQuantifierPrefixModel

namespace NPOracle.TodaExistential.Quantifiers

open ParityIsolation

def CoinPosition : Quantifiers → Type
  | .done => Empty
  | .existsBits n rest => (Fin (2 * rounds n) × CoinPosition rest) ⊕ (Bool × Coin n)
  | .forallBits n rest => (Fin (2 * rounds n) × CoinPosition rest) ⊕ (Bool × Coin n)

instance coinPositionFintype : (qs : Quantifiers) → Fintype (CoinPosition qs)
  | .done => inferInstanceAs (Fintype Empty)
  | .existsBits n rest =>
    letI := coinPositionFintype rest
    inferInstanceAs (Fintype ((Fin (2 * rounds n) × CoinPosition rest) ⊕ (Bool × Coin n)))
  | .forallBits n rest =>
    letI := coinPositionFintype rest
    inferInstanceAs (Fintype ((Fin (2 * rounds n) × CoinPosition rest) ⊕ (Bool × Coin n)))

noncomputable instance coinPositionDecidableEq (qs : Quantifiers) : DecidableEq (CoinPosition qs) := Classical.decEq _

def decodeSeed : (qs : Quantifiers) → (CoinPosition qs → Bool) → Seed qs
  | .done, _ => ()
  | .existsBits _ rest, bits =>
    (fun i => decodeSeed rest (fun j => bits (.inl (i, j))),
      (decodeCoinTape (fun j => bits (.inr (false, j))), decodeCoinTape (fun j => bits (.inr (true, j)))))
  | .forallBits _ rest, bits =>
    (fun i => decodeSeed rest (fun j => bits (.inl (i, j))),
      (decodeCoinTape (fun j => bits (.inr (false, j))), decodeCoinTape (fun j => bits (.inr (true, j)))))

def encodeSeed : (qs : Quantifiers) → Seed qs → CoinPosition qs → Bool
  | .done, _, position => position.elim
  | .existsBits _ rest, tape, .inl (i, j) => encodeSeed rest (tape.1 i) j
  | .existsBits _ _, tape, .inr (false, j) => encodeCoinTape tape.2.1 j
  | .existsBits _ _, tape, .inr (true, j) => encodeCoinTape tape.2.2 j
  | .forallBits _ rest, tape, .inl (i, j) => encodeSeed rest (tape.1 i) j
  | .forallBits _ _, tape, .inr (false, j) => encodeCoinTape tape.2.1 j
  | .forallBits _ _, tape, .inr (true, j) => encodeCoinTape tape.2.2 j

def depth : Quantifiers → Nat
  | .done => 0
  | .existsBits _ rest | .forallBits _ rest => 1 + depth rest

def maxWidth : Quantifiers → Nat
  | .done => 0
  | .existsBits n rest | .forallBits n rest => max n (maxWidth rest)

end NPOracle.TodaExistential.Quantifiers
