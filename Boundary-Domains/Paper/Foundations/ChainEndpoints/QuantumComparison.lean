import Theoretical.Foundations.ChainEndpoints.RowPackings
import Theoretical.Foundations.Tables.Endpoints

/-! # Comparison of classical, quantum and packing independence -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

theorem parameter_chain {V : Type*} [Fintype V] (F : Coeff) (G : SimpleGraph V) :
    G.indepNum ≤ quantumNumber F G ∧ (quantumNumber F G : ℝ) ≤ strict F G.Adj := by
  have hm := quantum_maximum F G
  refine ⟨hm.2 (deterministic_rows F G),?_⟩
  obtain ⟨d,hd,P,hp⟩ := hm.1
  obtain ⟨hq,hr⟩ := hp.columns
  have hl := hq.le_envelope hd
  rw [score,hr,Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity : (d:ℝ) ≠ 0)] at hl
  exact hl

end BoundaryDomains.Flips
