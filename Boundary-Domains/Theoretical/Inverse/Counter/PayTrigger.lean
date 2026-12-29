import Theoretical.Inverse.Counter.OneSelect
import Theoretical.Inverse.Counter.LocalRows
import Theoretical.Inverse.Counter.NextRegister

/-! # The enabled branch at the prescribed control state -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

variable [DecidableEq Q] [DecidableEq K] {g h : Panel Q K V → R}
  {C : Machine Q K} {T : TableCode Q V J} {v : V}

theorem selected (ha : Accurate D x (C.state t) g)
    (hc : ∀ j, D.rk (value (combine g h) ((panel C T v).step j)) ≤ x) :
    D.Close (3*x) (value (combine g h) (selector C (C.line t))) 1 := by
  let i := C.ask (C.state t).1
  have h₀ := hc (.inl (false,i))
  have h₁ := hc (.inl (true,i))
  simp only [panel,value_first_bit,value_second_bit] at h₀ h₁
  have hs := ha (.inl (C.state t).1)
  simp only [stateValue,↓reduceIte,scalar_one] at hs
  have he := ha (.inr i)
  rw [stateValue] at he
  have hm := hs.mul (read_bit he h₀ h₁)
  rw [mul_one] at hm
  rw [value_selector]
  exact hm.weak (by linarith)

theorem active_rows (ha : Accurate D x (C.state t) g)
    (hc : ∀ j, D.rk (value (combine g h) ((panel C T v).step j)) ≤ x)
    (i : Ctrl Q K ⊕ J) :
    D.rk (value (combine g h) (rowExpr C T (C.line t) i)) ≤ 4*x := by
  have he := (selected ha hc).left (value (combine g h) (rowExpr C T (C.line t) i))
  rw [mul_one] at he
  exact (keep_left he (hc (.inr (C.line t,i)))).trans (by linarith)

end BoundaryDomains.Controller
