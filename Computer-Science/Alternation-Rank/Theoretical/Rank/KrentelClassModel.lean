import Theoretical.Machines.BitOracle.BitBatchSubstitutionModel
import Paper.EmptyBisectionModel
import Theoretical.Hierarchy.Toda.TodaWitnessModel

namespace NPOracle

namespace Krentel

open BitOracleTime BitQuerySubstitution TodaExistential.Timed SATQueryCertificate

/-- Polynomial time with logarithmically many adaptive calls to one NP
language. The query bound applies to the actual trace on each input. -/
def InFPLogNP (f : List Bool → List Bool) : Prop :=
  ∃ L, InNP L ∧ ∃ (M : Machine) (time p : Polynomial Nat), ∀ w : List Bool,
    ∃ qs, TracedReturns M (characteristic L) w (f w) (time.eval w.length) qs ∧
      qs.length ≤ (p.eval w.length).log2 + 1

/-- A metric reduction may read both its original input and the single
value returned by the target. The frame delimits the original input. -/
def MetricReduction (f target : List Bool → List Bool) : Prop :=
  ∃ pre post : Generator, ∀ w, f w = post.generate (frame w (target (pre.generate w)))

def Complete (target : List Bool → List Bool) : Prop :=
  InFPLogNP target ∧ ∀ f, InFPLogNP f → MetricReduction f target

end Krentel

namespace EmptyRaw

open NegativeRaw

noncomputable def value (w : List Bool) : Nat :=
  (EmptySearch.search (D0.width w)).eval (EmptySearch.threshold (D0.eval w) (topSystem _))

/-- Big-endian, with leading zeros up to the search width. -/
noncomputable def exactBits (w : List Bool) : List Bool :=
  List.ofFn (binaryTranscript (rounds w) (value w))

end EmptyRaw

end NPOracle
