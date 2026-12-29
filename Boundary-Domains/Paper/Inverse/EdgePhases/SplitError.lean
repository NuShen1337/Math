import Paper.Inverse.EdgePhases.EdgePhases
import Theoretical.Inverse.EdgePhases.AlignCircular

/-! # Exact quartic with the angular discrepancy shared by 719 steps -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Reader Program RankCost Short Compiler RootTable
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d M : ℕ} {z : ℝ}

open Forms

theorem split_word_edge (a b : ℕ) (hM : 0 < M) (h : available Order M d)
    (hz : 0 < z) (hm : Real.pi / (719 * Real.sqrt 8 * z) ≤ M) :
    0 < d ∧ ∃ X : BoundaryDomains.Table (Register b 718) d, Feasible .complex X ∧
      ∀ j, ‖eval X (mainTests a b j)‖ ≤ Real.sqrt (edgeWidth j) * z := by
  obtain ⟨ξ,β,hξ,hβ,hr⟩ := aligned_scalar hM
  have hx := h ξ hξ
  have : NeZero d := ⟨hx.1.ne'⟩
  obtain ⟨T,U,V,hl,hT,hU,hV,h0,hu,he⟩ := hx.tables
  let c := rotation β * ξ.val
  let Z := c • (1 : Square d)
  have hc : c ∈ unitary ℂ := (unitary _).mul_mem (circle_unit _) ξ.property
  have hZ : Z ∈ unitary (Square d) := unitary_smul hc (unitary _).one_mem
  refine ⟨hx.1,_,shifted_feasible b 718 (mainWord Order) β hu hZ,?_⟩
  have hs : Z = rotation β • tailValue T U V (mainWord Order) 0 := by
    rw [tail_zero,he,smul_smul]
  refine shifted_tests a b (main_length Order) hl hT hU hV h0 hu hs hz.le ?_ ?_
  · rw [div_le_iff₀ (by positivity)]
    refine hβ.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    have h' := (div_le_iff₀ (by positivity)).mp hm
    convert h' using 1
    push_cast
    ring
  · change ‖quartic (c • (1 : Square d))‖ ≤ _
    rw [scalar_residual,show c^4-c^3-c^2-c+1 = 0 from hr,norm_zero]
    positivity

end BoundaryDomains.Phase
