import Statement.Bounds.LayerIntegral.LevelData

/-! # An integrated bound on levels on either side of the mean -/

noncomputable section
namespace BoundaryDomains.Bounds.Level

variable {d : ℕ}

/-- Below the mean, pay for every inactive eigenvalue. Above it, pay n
times the number still active. The two sides use the same clipped list. -/
def crossing (f : Fin d → ℝ) (a n w : ℝ) : ℝ :=
  count (fun _ : Fin d => a) w - count (fun i => min (f i) a) w +
    n*(count f w - count (fun i => min (f i) a) w)

end BoundaryDomains.Bounds.Level
