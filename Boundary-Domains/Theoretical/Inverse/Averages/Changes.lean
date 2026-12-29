import Theoretical.Inverse.EffectiveOrder.IndexSums
import Statement.Inverse.Shortening.RunData

/-! # Charging the cuts of a list to the changes inside it -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem changes_constant (a : Duo V) (n : ℕ) : changes (List.replicate n a) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.replicate_succ] at ih
      rw [List.replicate_succ,List.replicate_succ,changes,ih,ite_eq_left rfl,Nat.zero_add]

theorem constant_run (a : Duo V) (L : List (Duo V)) (h : changes (a::L) = 0) :
    a::L = List.replicate (a::L).length a := by
  induction L generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [changes] at h
    have hab : a = b := by
      by_contra hn
      rw [ite_eq_right hn] at h
      omega
    subst b
    rw [List.length_cons,List.replicate_succ]
    exact congrArg (List.cons a) (ih _ (by omega))

theorem changes_append (L M : List (Duo V)) :
    changes L + changes M ≤ changes (L++M) ∧ changes (L++M) ≤ changes L + changes M + 1 := by
  induction L with
  | nil => simp [changes]
  | cons a l ih =>
    cases l with
    | nil =>
      cases M with
      | nil => simp [changes]
      | cons b M =>
        rw [List.cons_append,List.nil_append,changes,changes]
        split <;> omega
    | cons b l =>
      rw [List.cons_append,List.cons_append,changes,changes]
      rw [List.cons_append] at ih
      omega

theorem changes_take_drop (L : List (Duo V)) (k : ℕ) :
    changes (L.take k) + changes (L.drop k) ≤ changes L := by
  have h := (changes_append (L.take k) (L.drop k)).1
  rwa [List.take_append_drop] at h

theorem repeated_changes (n : ℕ) (a : Duo V) (L : List (Duo V)) :
    changes (List.replicate n a ++ L) ≤ changes L + 1 := by
  simpa only [changes_constant,zero_add] using (changes_append (List.replicate n a) L).2

theorem repeat_cuts (m : I → ℕ) (p : I → Duo V) (L : List I) (n : ℕ) :
    changes ((L.flatMap fun i => List.replicate (m i) (p i)) ++ List.replicate n blank) ≤
      L.length := by
  induction L with
  | nil => simp [changes_constant]
  | cons i l ih =>
    rw [List.flatMap_cons,List.append_assoc,List.length_cons]
    exact (repeated_changes _ _ _).trans (Nat.add_le_add_right ih 1)

theorem padded_cuts [Fintype I] [IndexOrder I] (m : I → ℕ) (p : I → Duo V) :
    changes (padded m p) ≤ Fintype.card I := by
  simpa [padded,repeatBlocks,length_indices] using repeat_cuts m p (indices I) (2^depth m - ∑ i, m i)

theorem compact_count (n : ℕ) (L : List (Duo V)) :
    (compactTree n L).count ≤ n * changes L := by
  induction n generalizing L with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [compactTree]
    split
    · exact Nat.zero_le _
    · rename_i h
      rw [Tree.count,Nat.succ_mul]
      have hl := ih (L.take (2^n))
      have hr := ih (L.drop (2^n))
      have hb := Nat.mul_le_mul_left n (changes_take_drop L (2^n))
      rw [Nat.mul_add] at hb
      omega

theorem balanced_count [Fintype I] [IndexOrder I] (m : I → ℕ) (p : I → Duo V) :
    (balanced m p).count ≤ depth m * Fintype.card I := by
  exact (compact_count _ _).trans (Nat.mul_le_mul_left _ (padded_cuts m p))

end BoundaryDomains.Short
