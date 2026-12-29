import Theoretical.Inverse.ClockProgram.GateEvaluation
import Theoretical.Inverse.ClockProgram.ClockMetric
import Theoretical.Inverse.LayerPrice.AmplifyUnit
import Statement.Inverse.AverageOrders.MultiplierData
import Theoretical.Inverse.Division.CycleTuple

/-! # Replacing finitely many contractions by unitary pairs at a common amplification -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Factor

theorem realize_boxes {m : ℕ} (ha : AverageOrder F m) (hd : 0 < d) {f : Table V d}
    (hf : ∀ v, InBox F (f v)) :
    ∃ g : Table (Bool × V) (d*m), Feasible F g ∧ joinPair g = fun i => amplify m (f i) := by
  choose U T hu ht he using fun i => ha _ hd _ (hf i).field (hf i).small
  let g : Table (Bool × V) (d*m) := fun a => if a.1 then (T a.2).val else (U a.2).val
  refine ⟨g,?_,?_⟩
  · rintro ⟨_|_,i⟩
    · exact ⟨(U i).property,hu i⟩
    · exact ⟨(T i).property,ht i⟩
  · funext i
    change half (U i).val (T i).val = _
    rw [half,he,repeat_eq,smul_smul,show ((1/2:ℚ):ℂ)*2=1 by norm_num,one_smul]

theorem execute_boxes [Fintype J] {m : ℕ} (hm : 0 < m) (ha : AverageOrder F m)
    (L : J → Expr V) (hd : 0 < d) {f : Table V d} (hf : ∀ v, InBox F (f v))
    (ht : 0 ≤ t) : best F (fun j => insertExpr twins (L j)) t ≤ (numerator L t f:ℝ)/d := by
  obtain ⟨g,hg,he⟩ := realize_boxes ha hd hf
  refine (best_le _ _ _ (Nat.mul_pos hd hm)).trans ((price_le _ _ hg).trans_eq ?_)
  have h (j : J) :
      eval g (insertExpr twins (L j)) = amplify m (eval f (L j)) := by
    rw [← matrix_value,value_pair,he,matrix_value,amplified_eval]
  simp only [numerator,h,repeated_count _ _ ht,← Finset.sum_mul,Nat.cast_mul]
  exact mul_div_mul_right _ _ (by positivity : (m:ℝ) ≠ 0)

end BoundaryDomains.Controller
