import Theoretical.Machines.BitOracle.BitBlockRows
import Theoretical.Hierarchy.Advice.UniformSATCheck

namespace NPOracle.BatchAdvice

open BitEmit

variable {A : Type} {s : A → List Bool} {w t q k : A → Nat} {g : A → Bool}

/-- The compiler needs a verifier for a selected occurrence and an
output computation for each trial. The threshold and majority count
occurrences in the original order, even for identical SAT questions. -/
theorem certificates_writer (ht : Counts s t) (hq : Counts s q) (hk : Counts s k)
    (hg : Tests s g)
    (queries : ∀ a, Fin (t a) → Fin (q a) → BooleanCircuit (w a))
    (out : ∀ a, Fin (t a) → Transcript (q a) → Bool)
    (mask : ∀ a, Fin (t a) → Transcript (q a))
    (assign : ∀ a, Fin (t a) → Fin (q a) → Transcript (w a))
    (hm : Tests (rowInput s (fun a => t a * q a)) (fun z =>
      mask z.1 (finProdFinEquiv.symm z.2).1 (finProdFinEquiv.symm z.2).2))
    (check : Tests (rowInput s (fun a => t a * q a)) (fun z =>
      let ij := finProdFinEquiv.symm z.2
      (queries z.1 ij.1 ij.2).eval (assign z.1 ij.1 ij.2)))
    (vote : Tests (rowInput s t) (fun z => out z.1 z.2 (mask z.1 z.2))) :
    Tests s (fun a => checkSATCertificates (queries a) (out a) (k a) (g a) (mask a) (assign a)) := by
  have yes := Counts.bits (ht.mul hq) (fun a i =>
    mask a (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) hm
  have all := Tests.allBits (ht.mul hq) (fun a i =>
    let ij := finProdFinEquiv.symm i
    !mask a ij.1 ij.2 || (queries a ij.1 ij.2).eval (assign a ij.1 ij.2)) (hm.not.or check)
  have count := Counts.bits ht (fun a i => out a i (mask a i) == g a) (vote.beq (hg.row t))
  exact (all.and (hk.le yes)).and (ht.lt ((Counts.constant s 2).mul count))

end NPOracle.BatchAdvice
