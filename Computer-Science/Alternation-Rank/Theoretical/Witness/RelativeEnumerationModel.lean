import Theoretical.Witness.RelativeCodeModel
import Mathlib.Data.Finsupp.Encodable

namespace NPOracle.OracleDiagonal.Relative

/-- The three finite coefficient lists encode the verifier clock, the
outer clock, and the number of random bits. -/
abbrev Description := Code × Code × (Nat →₀ Nat) × (Nat →₀ Nat) × (Nat →₀ Nat)

def unpack (d : Description) : Machine :=
  ⟨d.1,⟨d.2.1,⟨⟨d.2.2.1⟩⟩⟩,⟨⟨d.2.2.2.1⟩⟩,⟨⟨d.2.2.2.2⟩⟩⟩

noncomputable def enumerate (n : Nat) : Machine :=
  unpack ((Encodable.decode n : Option Description).getD ([],[],0,0,0))

end NPOracle.OracleDiagonal.Relative
