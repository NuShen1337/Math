import Statement.Inverse.CounterCode.MachineData

/-! # Reading an interval of the tape in chronological order -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable (g : ℕ → Mark)

theorem slice_start (a n : ℕ) : slice g a (n+1)=g a :: slice g (a+1) n := by
  simp [slice,List.range_succ_eq_map,List.map_map,Function.comp_def,
    Nat.add_left_comm,Nat.add_comm]

theorem slice_end (a n : ℕ) : slice g a (n+1)=slice g a n ++ [g (a+n)] := by
  simp [slice,List.range_succ]

theorem slice_get (h : j<n) : (slice g a n)[j]?=some (g (a+j)) := by
  simp [slice,h]

end BoundaryDomains.Counter
