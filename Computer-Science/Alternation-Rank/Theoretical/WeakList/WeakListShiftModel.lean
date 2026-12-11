import Theoretical.Witness.ProbabilityModel

open scoped BigOperators

namespace NPOracle.WeakList

scoped instance : Std.Commutative xor := ⟨Bool.xor_comm⟩
scoped instance : Std.Associative xor := ⟨Bool.xor_assoc⟩

/-- Clip a real number to `[-1, 1]`. -/
def clipUnit (x : ℝ) : ℝ :=
  max (-1) (min 1 x)

/-- Sign `(-1)^b ∈ {1, -1}` of a Boolean bit. -/
def boolSign (b : Bool) : ℝ :=
  if b then -1 else 1

/-- Boolean inner product modulo 2. -/
def boolInner {k : Nat} (x z : Fin k → Bool) : Bool :=
  (Finset.univ : Finset (Fin k)).fold xor false fun i => x i && z i

/-- Subset XOR `⨁_{j ∈ S} v_j` over `Fin ℓ → Fin k → Bool`. -/
def subsetXor {ℓ k : Nat} (v : Fin ℓ → Fin k → Bool) (S : Finset (Fin ℓ)) : Fin k → Bool :=
  fun i => S.fold xor false fun j => v j i

/-- Standard basis vector `e_i` flipped onto `x`. -/
def flipBit {k : Nat} (x : Fin k → Bool) (i : Fin k) : Fin k → Bool :=
  fun j => if j = i then !x j else x j

/-- Predicted `i`-th bit in the single-batch Goldreich–Levin decoder for guess vector `b`
and predictor answers `ans S i` on query `flipBit (subsetXor v S) i`. -/
def glPredictBit {ℓ k : Nat} (ans : Finset (Fin ℓ) → Fin k → Bool)
    (b : Fin ℓ → Bool) (i : Fin k) : Bool :=
  let nonempty := (Finset.univ : Finset (Finset (Fin ℓ))).filter Finset.Nonempty
  let votesOne := nonempty.filter fun S =>
    xor (ans S i) (S.fold xor false b) = true
  decide (nonempty.card < 2 * votesOne.card)

/-- Full Goldreich–Levin candidate list indexed by inner-product guesses `b : Fin ℓ → Bool`
(size `2^ℓ`). -/
def glCandidateList {ℓ k : Nat} (ans : Finset (Fin ℓ) → Fin k → Bool) :
    (Fin ℓ → Bool) → (Fin k → Bool) :=
  fun b i => glPredictBit ans b i

end NPOracle.WeakList
