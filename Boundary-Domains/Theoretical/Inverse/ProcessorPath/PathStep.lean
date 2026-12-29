import Theoretical.Inverse.ProcessorPath.StartValues

/-! # Exact residuals at internal steps and at a change of witness -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable {f : ℕ → Op V} {g : Core → Square d} {T : ℕ → ℕ} {l j i : ℕ} {z : ℝ}

theorem Segment.advance (h : Segment f n l) (g : Core → Square d) (Y : Table (Bus V) d)
    (hj : j ≤ l) (hy : j<l → Y=evidence f n g (j+1)) (i : Cell V) :
    value (combine (evidence f n g j) Y) (rules (f (n+j)) (.inr (.inr (.inl i))))=0 := by
  rcases hj.eq_or_lt with rfl|hlt
  · simp only [rules,h.last,↓reduceIte,value_zero]
  · rw [eval_move _ _ _ _ (h.live _ hlt),hy hlt]
    exact sub_self _

theorem Realizes.local_step (h : Realizes F f n l s r z g) (hf : Segment f n l) (hs : 0 ≤ s)
    (hj : j ≤ l) (Y : Table (Bus V) d) (hy : j<l → Y=evidence f n g (j+1)) (i : Lines V) :
    ‖value (combine (evidence f n g j) Y) (rules (f (n+j)) i)‖ ≤ s := by
  rcases i with i|i|i|b
  · rw [eval_core,evidence_data,walk_core,h.defect,norm_zero]; exact hs
  · rw [hf.seeded g Y hj,norm_zero]; exact hs
  · rw [hf.advance g Y hj hy,norm_zero]; exact hs
  · cases b with
    | false => rw [eval_test]; exact h.test j hj
    | true => rw [eval_reward,evidence_data,evidence,sub_self,norm_zero]; exact hs

end BoundaryDomains.Controller
