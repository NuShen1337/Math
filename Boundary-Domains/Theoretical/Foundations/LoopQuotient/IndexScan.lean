import Theoretical.Foundations.LoopQuotient.ScanLabels

/-! # Testing edges between the retained representatives -/

namespace BoundaryDomains.Bounded

open scoped Classical

variable {A : Type} {S : Frame A} {n k : A → ℕ} {q b : A → ℕ → ℕ → Prop}

theorem scan_edge (hn : Quick S n)
    (hq : Test (extend (extend S)) (fun x => q x.1.1 x.1.2 x.2))
    (hb : Test (extend (extend S)) (fun x => b x.1.1 x.1.2 x.2)) :
    Test (extend (extend S)) (fun x => b x.1.1
      (labelAt (q x.1.1) (n x.1.1) x.1.2) (labelAt (q x.1.1) (n x.1.1) x.2)) := by
  have hj : Quick (extend S) (fun x => labelAt (q x.1) (n x.1) x.2) :=
    scan_index (q := fun x => q x.1) hn.up Quick.index (skip_counter hq)
  exact hb.comp (((Pull.up.comp Pull.up).pair hj.up).pair (hj.comp Pull.up.lift))

end BoundaryDomains.Bounded
