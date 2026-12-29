import Statement.Foundations.LoopQuotient.FirstVisit
import Theoretical.Foundations.FiniteTestLoops.LoopQuant

/-! # Counting first appearances by bounded scans -/

namespace BoundaryDomains.Bounded

open scoped Classical

variable {A : Type} {S : Frame A} {n k : A → ℕ} {q b : A → ℕ → ℕ → Prop}

theorem scan_first (hq : Test (extend (extend S)) (fun x => q x.1.1 x.1.2 x.2)) :
    Test (extend S) (fun x => firstVisit (q x.1) x.2) := by
  exact Quick.index.all_lt hq.not

theorem scan_width (hn : Quick S n)
    (hq : Test (extend (extend S)) (fun x => q x.1.1 x.1.2 x.2)) :
    Quick S (fun a => labelCount (q a) (n a)) := by
  exact hn.sum (scan_first hq).asNat

theorem skip_counter (hq : Test (extend (extend S)) (fun x => q x.1.1 x.1.2 x.2)) :
    Test (extend (extend (extend S))) (fun x => q x.1.1.1 x.1.2 x.2) := by
  exact hq.comp Pull.up.lift.lift

theorem scan_index (hn : Quick S n) (hk : Quick S k)
    (hq : Test (extend (extend S)) (fun x => q x.1.1 x.1.2 x.2)) :
    Quick S (fun a => labelAt (q a) (n a) (k a)) := by
  have hl : Quick (extend S) (fun x => labelCount (q x.1) x.2) :=
    scan_width (q := fun x => q x.1) Quick.index (skip_counter hq)
  have h := (scan_first hq).and (hl.eq hk.up)
  exact hn.sum (h.ite Quick.index (Quick.const 0))

end BoundaryDomains.Bounded
