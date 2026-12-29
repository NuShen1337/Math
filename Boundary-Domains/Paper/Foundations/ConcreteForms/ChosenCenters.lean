import Theoretical.Foundations.ConcreteForms.NormalCoordinates
import Paper.Foundations.Quantifiers.ChosenForms

/-! # Stationarity at the three centers of the very same near-minimizing triple -/

noncomputable section
namespace BoundaryDomains.Forms

open RankCost Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d : ℕ} {A B C : Sq d}

variable {G : Type} [Group G] [Fintype G] {ρ σ τ : G →* Sq d} [NeZero d]

theorem projected_bound {η : ℝ} (ha : Admissible ρ A) (hb : B.PosDef) (hc : C.PosDef)
    (hn : NearAt ρ A B C (η/2)) :
    frobeniusSquare (projectedTangent ρ A B C) ≤ 16 * η := by
  obtain ⟨hu,hi,he⟩ := sqrt_frame ha.1
  have hj := Matrix.nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)
  have hh := average_hermitian (transport ρ hi)
    ((tangent_trace ha.1 hb).1.add (tangent_trace ha.1 hc).1)
  have ht : projectedTangent ρ A B C =
      average (transport ρ hi) (relativeTangent A B + relativeTangent A C) := by
    simp only [projectedTangent,average,transport_apply,hj]
  rw [frobeniusSquare,ht,hh.eq,tangent_offset ha.1,tangent_offset ha.1]
  exact nearAt_stationary ha hb hc hn _ hi he

theorem chosen_centers {η : ℝ}
    (ha : Admissible ρ A) (hb : Admissible σ B) (hk : Admissible τ C)
    (hx : metricLoss A B C ≤ sInf {x | ∃ U V W, Admissible ρ U ∧ Admissible σ V ∧
      Admissible τ W ∧ metricLoss U V W = x} + η/2) :
    frobeniusSquare (projectedTangent ρ A B C) ≤ 16 * η ∧
    frobeniusSquare (projectedTangent σ B C A) ≤ 16 * η ∧
    frobeniusSquare (projectedTangent τ C A B) ≤ 16 * η := by
  obtain ⟨h₁,h₂,h₃⟩ := nearAt_of_totalLoss ha hb hk (near_totalLoss_of_metricLoss ha hb hk hx)
  exact ⟨projected_bound ha hb.1 hk.1 h₁,projected_bound hb hk.1 ha.1 h₂,
    projected_bound hk ha.1 hb.1 h₃⟩

end BoundaryDomains.Forms
