import Statement.Foundations.Coefficients.EntriesData
import Theoretical.Foundations.Coefficients.FieldArithmetic

/-! # Closure of rectangular matrices over the coefficient field -/

noncomputable section
namespace BoundaryDomains.Entries

open Matrix
open scoped Matrix

variable {α β γ ι : Type} {F : Coeff} {A B : Matrix α β ℂ}

theorem zero (F : Coeff) : Entries F (0 : Matrix α β ℂ) := by
  exact fun _ _ => F.zero

theorem one [DecidableEq α] (F : Coeff) : Entries F (1 : Matrix α α ℂ) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact F.one
  · exact F.zero

theorem add (h : Entries F A) (k : Entries F B) : Entries F (A+B) := by
  exact fun i j => Coeff.add (h i j) (k i j)

theorem neg (h : Entries F A) : Entries F (-A) := by
  exact fun i j => Coeff.neg (h i j)

theorem sub (h : Entries F A) (k : Entries F B) : Entries F (A-B) := by
  exact fun i j => Coeff.sub (h i j) (k i j)

theorem star (h : Entries F A) : Entries F Aᴴ := by
  exact fun i j => Coeff.conj (h j i)

theorem mul [Fintype β] {C : Matrix β γ ℂ} (h : Entries F A) (k : Entries F C) :
    Entries F (A*C) := by
  exact Coeff.product h k

theorem smul (h : Entries F A) {z : ℂ} (k : F.admits z) : Entries F (z • A) := by
  exact fun i j => Coeff.mul k (h i j)

theorem sum {T : ι → Matrix α β ℂ} (s : Finset ι) (h : ∀ a ∈ s, Entries F (T a)) :
    Entries F (∑ a ∈ s, T a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact zero F
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

end BoundaryDomains.Entries
