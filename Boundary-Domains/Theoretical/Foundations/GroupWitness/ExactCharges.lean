import Theoretical.Foundations.GroupProgram.RankBudget
import Theoretical.Foundations.GroupWitness.RecordedWord
import Theoretical.Foundations.GroupWitness.PlaceWords

/-! # Exact rank charges, including repeated occurrences of a word -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

variable {T U V : Table d} {Z : Sq d} {w : Text}

theorem assigned_price (a b : ℕ) (hw : w.length = n+2)
    (h : Links T U V) (hT : T 1 = 1) (hU : U 1 = 1) (hV : V 1 = 1)
    (hu : ∀ g, (T g).val ∈ unitary (Sq d) ∧
      (U g).val ∈ unitary (Sq d) ∧ (V g).val ∈ unitary (Sq d)) (Z : Sq d) :
    numerator (tests a b n w) 0 (assignment b n w T U V Z) = expense a b T U V w Z := by
  rw [count_occurrences,totalBill,multiplication_bill (table_entry h hT hU hV),
    assigned_power_bill,expense]
  have hw' (i : Fin b) : wordBill w (assignment b n w T U V Z) i = wordError T U V w Z :=
    assigned_word hw (assigned_letter h hT hU hV hu) i
  simp only [hw',Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

theorem price_from_tables (a b : ℕ) (hw : w.length = n+2)
    (h : Links T U V) (hT : T 1 = 1) (hU : U 1 = 1) (hV : V 1 = 1)
    (hu : ∀ g, (T g).val ∈ unitary (Sq d) ∧
      (U g).val ∈ unitary (Sq d) ∧ (V g).val ∈ unitary (Sq d)) (hz : Z ∈ unitary (Sq d)) :
    price .complex (tests a b n w) d 0 ≤ (expense a b T U V w Z:ℝ)/d := by
  have hp := price_le (tests a b n w) 0 (assignment_feasible b n w hu hz)
  rw [assigned_price a b hw h hT hU hV hu] at hp
  exact hp

end BoundaryDomains.RootTable
