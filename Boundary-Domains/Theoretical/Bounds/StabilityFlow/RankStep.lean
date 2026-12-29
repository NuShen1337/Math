import Statement.Bounds.Flow.FlowData
import Theoretical.Foundations.Tables.Optimality
import Theoretical.Foundations.Tables.Edge

/-! # Missing an integral target by less than one column -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

theorem rank_step {q : ℕ} (hd : 0 < d) (hp : Fits F E z P)
    (h : (q:ℝ)-x ≤ score P) (hx : x*d < 1) : Reaches F E z q d := by
  exact ⟨hd,P,hp,grid_lock hd (by rwa [mul_comm]) P h⟩

theorem rank_barrier {q : ℕ} (hd : 0 < d) (hz : 0 ≤ z) (h : ¬ Reaches F E z q d) :
    optimum F E d z ≤ (q:ℝ)-1/d := by
  obtain ⟨P,hp,he⟩ := optimum_attained F E d hz
  rw [← he]
  by_contra! hs
  apply h
  apply rank_step (x := (q:ℝ) - score P) hd hp (by simp)
  exact (lt_div_iff₀ (by positivity : 0 < (d:ℝ))).mp (sub_lt_comm.mp hs)

end BoundaryDomains.Bounds.Flow
