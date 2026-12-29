import Theoretical.Inverse.CounterPath.StateStep
import Theoretical.Inverse.CounterPath.StateBox

/-! # Stopping the trajectory outside a finite prefix -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable [DecidableEq Q] [DecidableEq K]
  {F : Coeff} {d : ℕ} {C : Machine Q K} {T : TableCode Q V J} {v : V}
  {u : ℕ → ℝ} {f : ℕ → Table V d}

theorem stopped_before (C : Machine Q K) (f : ℕ → Table V d) (ht : t < n) :
    stopped C f n t=follow C f t := by
  simp only [stopped,ht,↓reduceIte]

theorem Path.window (h : Path F C T v u n s r f) (hn : 0 < n) (hs : 0 ≤ s) :
    Window F (panel C T v) u n s r (stopped C f n) := by
  constructor
  · intro t ht
    rw [stopped_before _ _ ht]
    exact follow_box C (h.boxes t ht)
  · intro i
    simp [stopped]
  · intro i
    rw [stopped_before _ _ hn]
    change ‖value (follow C f 0) (difference (.var (register i))
      (.const (stateValue (C.state 0) i)))‖ ≤ s
    rw [value_sub,show value (follow C f 0) (.var (register i))=
      value (follow C f 0) (.const (stateValue (C.state 0) i)) by rfl,sub_self,norm_zero]
    exact hs
  · intro t ht i
    rw [stopped_before _ _ (by omega : t<n),stopped_before _ _ ht]
    rcases row_exact C T f t v i with e|⟨j,e⟩
    · rw [e,norm_zero]; exact hs
    · rw [e]; exact h.run _ ht _
  · intro t ht
    rw [stopped_before _ _ ht]
    exact h.proj t ht
  · intro t ht
    rw [stopped_before _ _ ht]
    exact h.read t ht

end BoundaryDomains.Controller
