import Theoretical.Inverse.ClockProgram.ClockNames
import Theoretical.Inverse.ClockProgram.TranslateClock
import Theoretical.Inverse.Pullback.PullTree

/-! # The clock equations imply the full shift law -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

open RankRing

variable [Algebra ℂ R] {p : ℚ} {M : Local V I J} {k : ℕ} {f : Code V → R}

theorem Tested.law (h : Tested D M p r f) (m : Metric D) (g : Prepared D f)
    (hr : 0 ≤ r) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    Law D p r (split f) := by
  refine ⟨m,hr,hp,hp',m.dial_adj f,g.dial_bound m,fun i => g (column false i),
    fun i => g (column true i),?_,?_,?_,?_,?_⟩
  · have he := h (.inr (.inr (.inr (.inl false))))
    rw [wire_iso] at he
    exact he
  · have he := h (.inr (.inr (.inr (.inl true))))
    rw [wire_iso] at he
    exact he
  · intro i j
    have he := h (.inr (.inr (.inr (.inr (.inl (i,j))))))
    rw [wire_row] at he
    exact he
  · intro i
    have he := h (.inr (.inr (.inr (.inr (.inr (false,i))))))
    rw [wire_clock] at he
    exact he
  · intro i
    have he := h (.inr (.inr (.inr (.inr (.inr (true,i))))))
    rw [wire_clock] at he
    rw [Complex.ofReal_ratCast]
    exact he

theorem Tested.commute (h : Tested D M p r f) (i : Bool × V) :
    D.Close r ((split f).H*Paired f i) (Paired f i*(split f).H) := by
  have he := h (.inr (.inr (.inl i)))
  rw [wire_cross] at he
  exact he

theorem Tested.compl (h : Tested D M p r f) (v : V) :
    D.Close r ((split f).H*(1-f (letter v))) ((1-f (letter v))*(split f).H) := by
  have hx : D.Close r ((split f).H*f (letter v)) (f (letter v)*(split f).H) :=
    h.commute (false,v)
  rw [mul_sub,mul_one,sub_mul,one_mul]
  simpa only [zero_add] using ((D.near (split f).H le_rfl).sub hx)

end BoundaryDomains.Controller
