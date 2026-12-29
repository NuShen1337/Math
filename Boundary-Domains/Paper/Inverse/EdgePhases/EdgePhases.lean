import Theoretical.Inverse.EdgePhases.OffsetTests
import Paper.Inverse.Phases.CompositePhase

/-! # Exact word with all the error in the five-term test -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Reader Program RankCost Short Compiler RootTable
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d M : ℕ} {z : ℝ}

open Forms

theorem exact_word_edge (a b : ℕ) (hM : 0 < M) (h : available Order M d)
    (hz : 0 < z) (hm : 10*Real.pi / (Real.sqrt 30 * z) ≤ M) :
    0 < d ∧ ∃ X : BoundaryDomains.Table (Register b 718) d, Feasible .complex X ∧
      ∀ j, ‖eval X (mainTests a b j)‖ ≤ Real.sqrt (edgeWidth j) * z := by
  obtain ⟨ξ,hξ,hr⟩ := small_scalar M hM
  have hx := h ξ hξ
  have : NeZero d := ⟨hx.1.ne'⟩
  obtain ⟨T,U,V,hl,hT,hU,hV,h0,hu,he⟩ := hx.tables
  let Z := ξ.val • (1 : Square d)
  have hZ : Z ∈ unitary (Square d) := unitary_smul ξ.property (unitary _).one_mem
  refine ⟨hx.1,_,shifted_feasible b 718 (mainWord Order) 0 hu hZ,?_⟩
  have hs : Z = rotation 0 • tailValue T U V (mainWord Order) 0 := by
    rw [tail_zero,he]
    simp [rotation,Z]
  refine shifted_tests a b (main_length Order) hl hT hU hV h0 hu hs hz.le ?_ ?_
  · rw [abs_zero,zero_div]
    positivity
  · rw [scalar_residual]
    refine hr.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    rw [mul_comm _ (M : ℝ)]
    exact (div_le_iff₀ (by positivity)).mp hm

end BoundaryDomains.Phase
