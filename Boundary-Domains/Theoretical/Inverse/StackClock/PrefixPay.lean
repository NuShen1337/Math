import Statement.Inverse.StackClock.WindowData
import Theoretical.Inverse.ClockProgram.Execute
import Theoretical.Inverse.LayerPrice.ChargeScalar

/-! # Amplifying the entire trajectory with one common coefficient -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem value_repeat (f : Table V d) (k : ℕ) (e : Expr V) :
    value (fun i => amplify k (f i)) e = amplify k (value f e) := by
  rw [matrix_value,matrix_value,amplified_eval]

theorem Window.amplified {Z' : ℕ → Table V d} (h : Window F M u n s r Z') (hk : 0 < k) :
    Window F M u n s r (fun i j => amplify k (Z' i j)) := by
  refine ⟨fun t ht i => (h.boxes _ ht i).rep _,fun i => ?_,fun i => ?_,?_,?_,?_⟩
  · rw [h.stop,map_zero]
  · rw [value_repeat]
    exact repeat_small _ (h.first i)
  · intro t ht j
    have hc : combine (fun i => amplify k (Z' t i)) (fun i => amplify k (Z' (t+1) i)) =
        fun i => amplify k (combine (Z' t) (Z' (t+1)) i) := by
      funext i
      rcases i with ⟨_|_,i⟩ <;> rfl
    rw [hc,value_repeat]
    exact repeat_small _ (h.next t ht j)
  · exact fun t ht => map_projection _ (amplify_mul k) (amplify_star k) (h.proj t ht)
  · intro t ht
    rw [amplify_rank k (h.proj t ht),Nat.cast_mul,Nat.cast_mul,
      mul_div_mul_right _ _ (by positivity : (k:ℝ) ≠ 0)]
    exact h.read t ht

end BoundaryDomains.Controller
