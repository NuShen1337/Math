import Theoretical.Inverse.Timetable.TimesBasic

/-! # The cursor either stays in its segment or enters the next one -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

variable {T : ℕ → ℕ} {i j : ℕ}

theorem inside_segment (h : StrictMono T) (t : ℕ) :
    ∃ i j, t=start T i+j ∧ j ≤ duration T i ∧ i=epoch T t := by
  refine ⟨epoch T t,t-start T (epoch T t),(Nat.add_sub_of_le (epoch_left T t)).symm,
    Nat.sub_le_sub_right (epoch_right h t) _,rfl⟩

theorem epoch_inside (h : StrictMono T) (hj : j ≤ duration T i) :
    epoch T (start T i+j)=i :=
  epoch_eq h (Nat.le_add_right _ _) ((Nat.add_le_add_left hj _).trans_eq (at_end h i))

theorem stream_tick (h : StrictMono T) (u : ℕ → ℝ) (i : ℕ) :
    stream T u (T i) = u i := by
  simp only [stream,epoch_pay h,↓reduceIte]

theorem stream_inside (h : StrictMono T) (u : ℕ → ℝ) (hj : j < duration T i) :
    stream T u (start T i+j)=0 := by
  have hh : start T i+j < T i := (Nat.add_lt_add_left hj _).trans_eq (at_end h _)
  simp only [stream,epoch_inside h hj.le,hh.ne,↓reduceIte]

theorem UnitStream.sparse {u : ℕ → ℝ} (h : UnitStream u) (T : ℕ → ℕ) : UnitStream (stream T u) := by
  intro t
  unfold stream
  split
  · exact h _
  · exact ⟨le_rfl,zero_le_one⟩

end BoundaryDomains.Controller
