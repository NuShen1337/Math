import Theoretical.Transfer.Encoded.EncodedCommonOracleSample
import Theoretical.Probability.Isolation

/-! Exact raw-binary-menu equivalence, including the empty word at width zero. -/
namespace NuSeal.EncodedCommonOracle
open EncodedOracleDAG FiniteRealLaw

 theorem wordValue_injective (k : Nat) : Function.Injective (@NandArithmetic.wordValue k) := by
  induction k with
  | zero => intro a b _; funext i; exact Fin.elim0 i
  | succ k ih =>
    intro a b h
    have hd : a 0 = b 0 := by
      cases ha : a 0 <;> cases hb : b 0 <;>
        simp [NandArithmetic.wordValue,NandArithmetic.bitValue,ha,hb] at h ⊢ <;> omega
    have ht : (fun i : Fin k => a i.succ) = (fun i : Fin k => b i.succ) := by
      apply ih
      simp only [NandArithmetic.wordValue,hd] at h
      omega
    funext i
    refine Fin.cases hd (fun j => congrFun ht j) i

 theorem natWord_wordValue {k : Nat} (word : Bits k) :
    NandArithmetic.natWord k (NandArithmetic.wordValue word) = word := by
  apply wordValue_injective k
  exact NandArithmetic.wordValue_natWord k _ (NandArithmetic.wordValue_lt word)

/-- Numerical value and little-endian encoding are inverse at every width. -/
def menuEquiv (k : Nat) : Bits k ≃ Fin (2^k) where
  toFun := OracleRoutingCircuit.menuIndex
  invFun j := NandArithmetic.natWord k j.val
  left_inv := natWord_wordValue
  right_inv := OracleRoutingCircuit.menuIndex_natWord k

 theorem uniform_menuIndex (k : Nat) :
    (uniform (Bits k)).map (@OracleRoutingCircuit.menuIndex k) = uniform (Fin (2^k)) :=
  uniform_map_equiv (menuEquiv k)

 theorem uniform_natWord (k : Nat) :
    (uniform (Fin (2^k))).map (fun j => NandArithmetic.natWord k j.val) = uniform (Bits k) :=
  uniform_map_equiv (menuEquiv k).symm

 theorem uniform_menu_zero :
    (uniform (Bits 0)).map (@OracleRoutingCircuit.menuIndex 0) = pure (0 : Fin (2^0)) := by
  rw [uniform_menuIndex]
  apply eq_of_expect_eq
  intro test
  rw [expect_pure]
  simp [uniform,expect]

end NuSeal.EncodedCommonOracle
