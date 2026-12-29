import Paper.Inverse.Phases.PhaseTables
import Paper.Inverse.Phases.SinglePhase

/-! # The product order for independent short periods -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

open Program RankCost

theorem composite_phase {I : Type} (s : Finset I) (u : I → ℕ)
    (hc : Set.Pairwise (s : Set I) (fun i j => Nat.Coprime (u i) (u j)))
    (hp : ∀ i ∈ s, Nat.Coprime Order (u i)) (hu : ∀ i ∈ s, 2 ≤ u i) :
    let d := ∏ i ∈ s, phaseOrder Order (u i)
    let M := ∏ i ∈ s, u i
    0 < d ∧ ∃ (T U V : RootTable.Table d) (Z : Square d), Links T U V ∧
      T 1 = 1 ∧ U 1 = 1 ∧ V 1 = 1 ∧ errorSum T U V = 0 ∧
      (∀ g, (T g).val ∈ unitary (Square d) ∧ (U g).val ∈ unitary (Square d) ∧
        (V g).val ∈ unitary (Square d)) ∧ Z ∈ unitary (Square d) ∧
      Z = phase T U V ∧ ‖quartic Z‖ ≤ 10*Real.pi/M := by
  have : Fact Order.Prime := ⟨Forms.characteristic_prime⟩
  let d := ∏ i ∈ s, phaseOrder Order (u i)
  have h₀ : ∀ i ∈ s, 0 < u i := fun i hi => lt_of_lt_of_le (by decide) (hu i hi)
  obtain ⟨ξ,hξ,he⟩ := small_scalar _ (prod_pos h₀)
  have h := product_periods s u hc hp h₀ ξ hξ
  have : NeZero d := ⟨h.1.ne'⟩
  obtain ⟨T,U,V,hl,hT,hU,hV,hc',hu',hp'⟩ := h.tables
  refine ⟨h.1,T,U,V,ξ.val • (1 : Square d),hl,hT,hU,hV,hc',hu',?_,hp'.symm,?_⟩
  · constructor
    · rw [star_smul,star_one,smul_mul_assoc,one_mul,smul_smul,ξ.property.1,one_smul]
    · rw [star_smul,star_one,smul_mul_assoc,one_mul,smul_smul,ξ.property.2,one_smul]
  · exact (scalar_residual (d:=d) _).trans_le he

end BoundaryDomains.Phase
