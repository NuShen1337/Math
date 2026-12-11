import Theoretical.Hierarchy.Toda.TodaSharpModel
import Theoretical.Hierarchy.Toda.TodaSharpBitInput
import Theoretical.Machines.Core.BinaryWord

namespace NPOracle.TodaExistential.Timed.CountAccess

open BitOracleTime ThresholdEncoding BitOracleCount

theorem width_exists {f : List Bool → Nat} (h : InSharpP f) :
    ∃ p : Polynomial Nat, ∀ q : List Bool, f q < 2 ^ p.eval q.length := by
  classical
  obtain ⟨P,_,rfl⟩ := h
  refine ⟨P.witness + 1,fun q => ?_⟩
  have bound : P.count q ≤ Fintype.card (Transcript (P.witness.eval q.length)) :=
    Finset.card_filter_le _ _
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at bound
  rw [Polynomial.eval_add,Polynomial.eval_one]
  exact bound.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem reply_length {p : Polynomial Nat} {f : List Bool → Nat}
    (fits : ∀ q : List Bool, f q < 2 ^ p.eval q.length) (q : List Bool) :
    (reply f q).length ≤ p.eval q.length := by
  rw [reply,encodeNat_length]
  exact Nat.size_le.mpr (fits q)

theorem stream_digit (p : Polynomial Nat) (f : List Bool → Nat) (i : Nat) (w : List Bool) :
    characteristic (stream p f) (false :: (unary i ++ w)) = (f w).testBit i :=
  bit_query f i w

theorem stream_more (p : Polynomial Nat) (f : List Bool → Nat) (i : Nat) (w : List Bool) :
    characteristic (stream p f) (true :: (unary i ++ w)) = decide (i < p.eval w.length) := by
  apply Bool.eq_iff_iff.mpr
  simp [characteristic,stream,index_eq,argument_eq]

def digits (n k : Nat) := ((List.range k).map n.testBit).reverse

theorem digits_succ (n k : Nat) : digits n (k+1) = n.testBit k :: digits n k := by
  simp [digits,List.range_succ]

theorem canonical (n k : Nat) (fits : n < 2^k) :
    BinaryWord.trim (digits n k) = encodeNat n := by
  have eq : decode (digits n k) = n := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [CountDigit.decoded,digits,List.reverse_reverse]
    by_cases hi : i < k
    · simp [hi]
    · rw [Nat.testBit_lt_two_pow (fits.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))]
      simp [hi]
  rw [BinaryWord.trim_eq_encode]
  apply congrArg encodeNat
  unfold readNat
  rw [← decode_transcript,List.ofFn_get]
  exact eq

end NPOracle.TodaExistential.Timed.CountAccess
