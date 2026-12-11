import Theoretical.Witness.RelativeCodeModel

namespace NPOracle.OracleDiagonal.Relative.Search

open Polynomial

def bitStep (b : Bool) : Jump := ⟨1,[[.reg 0],[.tail 1],[.reg 2,.lit [b]]]⟩

/-- On the query 1^q 0 label, the second register starts with
two copies of the tail, hence one counter symbol per mark bit. -/
noncomputable def mark : Verifier where
  code := [
    .go ⟨1,[[.reg 0],[.tail 0,.tail 0],[]]⟩,
    .empty 1 2 3,
    .test [.reg 0,.reg 2] 4 5,
    .guess (bitStep true) (bitStep false),
    .halt [.lit [true]],
    .halt []]
  clock := 4 * X + 8

def tag (q : Nat) := List.replicate q true ++ [false]

def request (q cut : Nat) := tag q ++ List.ofFn (binaryTranscript q (cut-1))

/-- The label for the midpoint minus one consists of the known
prefix, a zero, and as many ones as there are later positions. -/
noncomputable def search : Machine where
  code := [
    .go ⟨1,[[.ones 0,.lit [false]],[.ones 0],[],[]]⟩,
    .empty 1 2 3,
    .halt [.reg 3],
    .queue [.reg 0,.reg 2,.lit [false],.tail 1] 4,
    .submit ⟨1,[[.reg 0],[.tail 1],[.reg 2,.reply],[.reply]]⟩]
  verifier := mark
  clock := 16 * X + 16
  coins := 0

end NPOracle.OracleDiagonal.Relative.Search
