import Theoretical.Witness.ProbabilityModel

namespace NPOracle

variable {n : Nat}

abbrev Parent (G : SignedDAG n) (i : Fin n) := {j : Fin i.val // G.pos i j ∨ G.neg i j}

noncomputable instance (G : SignedDAG n) (i : Fin n) : Fintype (Parent G i) := by
  classical
  exact Fintype.ofFinite _

end NPOracle
