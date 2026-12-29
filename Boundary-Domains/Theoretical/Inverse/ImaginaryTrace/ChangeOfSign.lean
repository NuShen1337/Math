import Theoretical.Inverse.ImaginaryTrace.ReverseWords
import Theoretical.Inverse.ImaginaryTrace.CropTable

/-! # A negative corner is conjugated globally, with no rank loss -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix RankRing Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι : Type} {m d n : ℕ} {J P U X : Square d} {A B : Block ℂ d m}

theorem conjugate_mul_matrix (S T : Square d) :
    conjugateMatrix (S*T) = conjugateMatrix S * conjugateMatrix T := by
  rw [conjugateMatrix,conjTranspose_mul,transpose_mul]
  rfl

theorem conjugate_table {T : Table ι d} (ht : Feasible .complex T) :
    Feasible .complex (conjugateMatrix ∘ T) := by
  intro i
  refine ⟨⟨?_,?_⟩,fun _ _ => trivial⟩
  · change conjugateMatrix (star (T i)) * conjugateMatrix (T i) = 1
    rw [← conjugate_mul_matrix,(ht i).1.1]
    simp [conjugateMatrix]
  · change conjugateMatrix (T i) * conjugateMatrix (star (T i)) = 1
    rw [← conjugate_mul_matrix,(ht i).1.2]
    simp [conjugateMatrix]

theorem conjugate_eval (T : Table ι d) (f : Expr ι) :
    eval (conjugateMatrix ∘ T) f = conjugateMatrix (eval T f) := by
  induction f with
  | var => rfl
  | const q => simp [eval,conjugateMatrix]
  | add f g hf hg => simp only [eval,hf,hg,conjugateMatrix,conjTranspose_add,transpose_add]
  | mul f g hf hg => rw [eval,eval,hf,hg,conjugate_mul_matrix]
  | adj f hf =>
    rw [eval,eval,hf]
    rfl

theorem orient_table (j : ι) {T : Table ι d} (ht : Feasible .complex T) :
    ∃ (r : ℕ) (Y : Table ι r), r ≤ d ∧ d ≤ 2*r ∧ Feasible .complex Y ∧
      Y j = Complex.I • (1 : Square r) ∧
      ∀ f : Expr ι, (eval Y f).rank ≤ (eval T f).rank + occurrences (cornerCost j T) f := by
  obtain ⟨r,V,z,W,hr,hb,hV,hz,hw,hj,h⟩ := cropped_table j ht
  have hl (f : Expr ι) := rank_of_intertwining hV (word_intertwine ht hw _ h f).1
  rcases hz with rfl|rfl
  · exact ⟨r,W,hr,hb,hw,hj,hl⟩
  refine ⟨r,conjugateMatrix ∘ W,hr,hb,conjugate_table hw,?_,fun f => ?_⟩
  · rw [Function.comp_apply,hj,conjugateMatrix]
    simp
  rw [conjugate_eval,conjugateMatrix,rank_transpose,rank_conjTranspose]
  exact hl f

end BoundaryDomains.Moment
