import Paper.CompleteNegative
import Theoretical.Witness.RandomCutSamplingModel

namespace NPOracle.RandomCutSampling

variable {d r b : Nat}

/-- The first d binary words label successful draws. The other r words
are distinct rejection labels, so every block has a unique inverse. -/
def binaryBlock (size : d+r = 2^b) : Transcript b ≃ Fin d ⊕ Fin r where
  toFun x := if h : binaryValue x < d then .inl ⟨binaryValue x,h⟩ else
    .inr ⟨binaryValue x - d, by have := binary_bound x; omega⟩
  invFun y := binaryTranscript b (y.elim Fin.val (fun i => d + i.val))
  left_inv x := by
    dsimp only
    split
    · exact encode_binaryValue x
    next h =>
      change binaryTranscript b (d + (binaryValue x - d)) = x
      rw [Nat.add_sub_of_le (Nat.le_of_not_gt h),encode_binaryValue]
  right_inv y := by
    cases y with
    | inl i =>
      simp [binaryValue_encode,Nat.mod_eq_of_lt (show i.val < 2^b by omega),i.isLt]
    | inr i =>
      simp [binaryValue_encode,Nat.mod_eq_of_lt (show d + i.val < 2^b by omega)]

def block {t : Nat} (x : Transcript (t*b)) (i : Fin t) : Transcript b :=
  fun j => x (finProdFinEquiv (i,j))

end NPOracle.RandomCutSampling

