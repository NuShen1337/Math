import Statement.Inverse.EffectiveDates.Timestamp
import Theoretical.Inverse.Timetable.TimesBasic

/-! # The least end markers agree with the supplied printing schedule -/

namespace BoundaryDomains.Counter

open Controller

variable {p : Cmd} {T : ℕ → ℕ}

theorem printed_forever (ht : Printed (printer p) T) : KeepsPrinting p := by
  exact fun a => ⟨T a,ht.inc.id_le a,ht.last a⟩

theorem nextDate_spec (h : KeepsPrinting p) (a : ℕ) :
    a ≤ nextDate p h a ∧ (printer p (nextDate p h a)).endRow = true ∧
      ∀ t : ℕ, a ≤ t → t < nextDate p h a → (printer p t).endRow = false := by
  obtain ⟨ha,he⟩ := Nat.find_spec (h a)
  exact ⟨ha,he,fun t hb ht => Bool.eq_false_iff.mpr fun e => Nat.find_min (h a) ht ⟨hb,e⟩⟩

theorem nextDate_start (h : KeepsPrinting p) (ht : Printed (printer p) T) (i : ℕ) :
    nextDate p h (start T i) = T i := by
  rw [nextDate,Nat.find_eq_iff]
  refine ⟨⟨start_le ht.inc i,ht.last i⟩,?_⟩
  rintro t ht' ⟨ha,he⟩
  have hh := ht.before i (t-start T i) (by unfold duration; omega)
  rw [Nat.add_sub_of_le ha,he] at hh
  contradiction

theorem timestamp_eq (h : KeepsPrinting p) (ht : Printed (printer p) T) :
    timestamp p h = T := by
  funext i
  induction i with
  | zero => exact nextDate_start h ht 0
  | succ i ih =>
    rw [timestamp,ih]
    exact nextDate_start h ht (i+1)

theorem timestamp_strictMono (h : KeepsPrinting p) : StrictMono (timestamp p h) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [timestamp]
  exact (nextDate_spec h _).1

end BoundaryDomains.Counter
