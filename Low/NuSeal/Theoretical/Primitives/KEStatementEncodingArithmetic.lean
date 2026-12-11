import Theoretical.Primitives.KEStatementEncodingPadded
import Theoretical.Source.SourceCircuitSemantics

/-! # Equality of the raw parser's unsigned codec and NAND arithmetic words -/
namespace NuSeal.KEStatementEncoding

/-- Every raw bit vector has the same exact natural value in both implementations. -/
theorem decodeNat_eq_wordValue {width : Nat} (bits : Fin width → Bool) :
    decodeNat bits = NandArithmetic.wordValue bits := by
  exact (SourceCircuitSemantics.wordValue_eq_bitVec bits).symm

theorem readField_eq_wordValue {p : Layout} (raw : Raw p) (field : Fin (fieldCount p)) :
    readField raw field = NandArithmetic.wordValue (fieldBits raw field) :=
  decodeNat_eq_wordValue _

end NuSeal.KEStatementEncoding
