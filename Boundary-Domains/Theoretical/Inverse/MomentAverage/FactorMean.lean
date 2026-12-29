import Theoretical.Inverse.MomentAverage.UnitaryPart
import Theoretical.Inverse.MomentAverage.TraceMeanBound

/-! # Cyclic averaging in every tracial factor, with no matrix representation hypothesis -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open BoundaryDomains.Moment
variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {P Q V W X Y : R}

theorem FiniteFactor.mean_witness (F : FiniteFactor τ) (ha : star X = X)
    {ε t : ℚ} (he : 0 < ε) (ht : ‖τ X - (t:ℂ)‖ ≤ (ε:ℝ)/3) :
    ∃ (N : ℕ) (W V : R), 0 < N ∧ W ∈ unitary R ∧ V ∈ unitary R ∧
      Moment.residual N t ε X W V = 0 := by
  let alg := F.leftAlgebra
  let ord := F.actionOrder
  let so := F.actionStarOrdered
  have h0 : τ 0 = 0 := by simpa using F.normalized 0
  have h1 : τ 1 = 1 := by simpa using F.normalized 1
  have hnt : Nontrivial R := ⟨0,1,fun e => zero_ne_one (h0.symm.trans ((congrArg τ e).trans h1))⟩
  have hep : 0 < (ε:ℝ) := by exact_mod_cast he
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * ‖X‖ / ((ε:ℝ)/6))
  have hnp : 0 < n := by
    have hnn : 0 < (n:ℝ) := (show 0 ≤ 2 * ‖X‖ / ((ε:ℝ)/6) by positivity).trans_lt hn
    exact_mod_cast hnn
  have hb := (div_lt_iff₀ (by positivity : 0 < (ε:ℝ)/6)).mp hn
  rw [← Complex.ofReal_ratCast] at ht
  obtain ⟨W,hw,hs,hl⟩ := F.mean_error F.norm_leftAlgebra ha hep ht hnp hb.le
  obtain ⟨V,hv,hv'⟩ := unitary_realizer hs he hl
  exact ⟨n,W,V,hnp,hw,hv,by rw [Moment.residual,← Complex.ofReal_ratCast t,
    Complex.coe_smul,hv',sub_self]⟩

end BoundaryDomains.Tracial
