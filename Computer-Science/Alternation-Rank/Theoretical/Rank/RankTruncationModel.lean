import Theoretical.Hierarchy.Advice.BatchSATCertificateModel
import Theoretical.Witness.ProbabilityModel

namespace NPOracle.RankTruncation

open BatchAdvice

def thresholds (p r : Nat) : Transcript (p+1) := fun i => decide (i.val < r)

def result {p : Nat} (base : Bool) (reply : Transcript (p+1)) (fair : Bool) : Bool :=
  if reply (Fin.last p) then fair else Bool.xor base (countBits reply % 2 == 1)

/-- The output on overflow uses a separate fair bit. -/
noncomputable def fallback {Ω : Type} (out : Ω → Bool) (over : Ω → Prop) (z : Ω × Bool) : Bool :=
  @ite Bool (over z.1) (Classical.propDecidable _) z.2 (out z.1)

noncomputable def first {Ω : Type} (out : Ω → Bool) (over : Ω → Prop) (xs : List Ω) (fair : Bool) : Bool :=
  xs.foldr (fun x y => @ite Bool (over x) (Classical.propDecidable _) y (out x)) fair

end NPOracle.RankTruncation
