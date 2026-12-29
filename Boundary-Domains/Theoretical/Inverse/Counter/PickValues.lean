import Statement.Inverse.Counter.PacketData
import Theoretical.Inverse.ClockProgram.FormEvaluation

/-! # Reading a state, a data location and a test gate -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

theorem value_now (g h : Panel Q K V → R) (i : Panel Q K V) :
    value (combine g h) (now i) = g i := by rfl

theorem value_other (f : V → R) (e : Expr V) : value f (other e)=1-value f e := by
  rw [other,value_sub,value_one]

theorem value_on (g h : Panel Q K V → R) (b : Bool) (i : K) :
    value (combine g h) (onBit b i) = if b then g (flag i) else 1-g (flag i) := by
  cases b
  · exact value_other _ _
  · rfl

theorem value_prod (f : V → R) (e a : Expr V) :
    value f (.mul e a)=value f e*value f a := by rfl

theorem value_selector (C : Machine Q K) (g h : Panel Q K V → R) (b : Q × Bool) :
    value (combine g h) (selector C b) =
      g (register (.inl b.1)) * (if b.2 then g (flag (C.ask b.1)) else 1-g (flag (C.ask b.1))) := by
  rw [selector,value_prod,value_now,value_on]

theorem value_first_bit (g h : Panel Q K V → R) (i : K) :
    value (combine g h) (checkBit (false,i))=g (flag i)*(1-g (register (.inr i))) := by
  rw [checkBit,value_prod,value_other,value_now,value_now]

theorem value_second_bit (g h : Panel Q K V → R) (i : K) :
    value (combine g h) (checkBit (true,i)) =
      (1-g (flag i))*((1-g (register (.inr i)))*g (slack i)-scalar (1/2)) := by
  rw [checkBit,value_prod,value_other,value_sub,value_prod,value_other,value_now,value_now,value_now]
  rfl

end BoundaryDomains.Controller
