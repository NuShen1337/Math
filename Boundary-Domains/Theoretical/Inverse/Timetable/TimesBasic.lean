import Statement.Inverse.Timetable.TimetableData

/-! # Every time belongs to exactly one segment -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

variable {T : ℕ → ℕ} {i j : ℕ}

theorem start_le (h : StrictMono T) (i : ℕ) : start T i ≤ T i := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => exact h (Nat.lt_succ_self i)

theorem at_end (h : StrictMono T) (i : ℕ) : start T i + duration T i=T i :=
  Nat.add_sub_of_le (start_le h i)

theorem epoch_le (h : StrictMono T) (t : ℕ) : epoch T t ≤ t :=
  Nat.sInf_le (show t ∈ {i | t ≤ T i} from h.id_le t)

theorem epoch_right (h : StrictMono T) (t : ℕ) : t ≤ T (epoch T t) :=
  Nat.sInf_mem (show {i | t ≤ T i}.Nonempty from ⟨t,h.id_le t⟩)

theorem epoch_left (T : ℕ → ℕ) (t : ℕ) : start T (epoch T t) ≤ t := by
  cases he : epoch T t with
  | zero => exact Nat.zero_le _
  | succ i =>
    rw [start]
    by_contra! ht
    have hh : epoch T t ≤ i := Nat.sInf_le (show i ∈ {k | t ≤ T k} from Nat.le_of_lt_succ ht)
    omega

theorem epoch_eq (h : StrictMono T) (ha : start T i ≤ t) (hb : t ≤ T i) :
    epoch T t=i := by
  have hh : epoch T t ≤ i := Nat.sInf_le (show i ∈ {k | t ≤ T k} from hb)
  apply hh.antisymm
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    rw [start] at ha
    exact h.lt_iff_lt.mp (lt_of_lt_of_le ha (epoch_right h t))

theorem epoch_pay (h : StrictMono T) (i : ℕ) : epoch T (T i)=i :=
  epoch_eq h (start_le h i) le_rfl

end BoundaryDomains.Controller
