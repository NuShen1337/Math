import Theoretical.Foundations.GameCoding.PartitionValid

/-! # Deciding whether a supplied clique count is valid -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

theorem computes_partition :
    Computes Zero (fun z : Graph × ℕ => HasPartition z.1.G z.2) := by
  have hc : Computes Zero (fun z : (Graph × ℕ) × ℕ =>
      assignment z.1.1 z.1.2 z.2) :=
    checks_assignment Run.fst.left Run.fst.right Run.snd
  exact (hc.ex_lt (Run.snd.npow Run.fst.order)).ext fun z => colour_search z.1 z.2

end BoundaryDomains.Effective
