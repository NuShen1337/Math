import Theoretical.Inverse.CoupledSquares.SignBounds
import Theoretical.Inverse.CoupledSquares.Slots

/-! # From approximate graph edges to consistent local measurements -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Forms Reader Pauli
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}
variable {F : Coeff} {i j : Fin r} {q q' : Context r} {c e : Cell} {v : Label r}

variable {U : Table (Node r) d} {T : Family r d}

theorem row_fits (h : Fits F (graph r).Adj z U) (q : Context r) :
    Fits F (fun i j => i ≠ j) z (splitRows U q) :=
  ⟨fun _ => h.proj _,fun _ => h.coeff _,fun _ _ hn => h.edge _ _ (same_test hn)⟩

theorem repaired_conflict (h : Fits F (graph r).Adj z U) (hr : ∀ q, Resolution 1 (T q))
    (ht : ∀ q a, ‖U (q,a) - T q a‖ ≤ 20*z)
    {a b : Answer} (he : (graph r).Adj (q,a) (q',b)) :
    ‖T q a * T q' b‖ ≤ 41*z := by
  have hd := mul_control (A := U (q,a)) (D := T q' b)
    (h.proj (q',b)).norm_le_one ((hr q).proj a).norm_le_one
  rw [norm_sub_rev] at hd
  linarith [norm_sub_norm_le (T q a*T q' b) (U (q,a)*U (q',b)),ht q a,ht q' b,h.edge _ _ he]

theorem read_consistent (h : Fits F (graph r).Adj z U) (hz : 0 ≤ z)
    (hr : ∀ q, Resolution 1 (T q)) (ht : ∀ q a, ‖U (q,a) - T q a‖ ≤ 20*z) :
    Consistent T (656*z) := by
  intro q c v hv
  unfold read
  by_cases he : q = (home v).1
  · rw [home_unique hv he,he,sub_self,norm_zero]
    positivity
  have hd := sign_bound (c := (home v).2) (e := c) (hr (home v).1) (hr q)
    (fun s t u => repaired_conflict h hr ht (cross_test (occurs_home v) hv (Ne.symm he) s t u))
  exact hd.trans_eq (by ring)

end BoundaryDomains.Coupled
