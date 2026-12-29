import Paper.Foundations.Groups.RootWord
import Paper.Foundations.Quantifiers.ChosenForms

/-! # Chosen forms for both repairs of the same three tables -/

noncomputable section
namespace BoundaryDomains.RootTable

open Forms RankCost LocalRepair
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {d : ℕ} {T U V : Table d} {δ : ℝ}

theorem repair_options (hT : T 1 = 1) (hU : U 1 = 1) (hV : V 1 = 1)
    (φ : ℂ ≃+* ℂ) (hd : δ = (errorSum T U V:ℝ) ∨
      δ = 242 * (errorSum T U V:ℝ) / Fintype.card (LocalTable Order)) :
    ∃ ρ σ τ, repairAt T φ ρ δ ∧ repairAt U φ σ δ ∧ repairAt V φ τ δ := by
  have single (S : Table d) (hs : S 1 = 1) (h : mass S ≤ errorSum T U V) :
      ∃ π, repairAt S φ π δ := by
    rcases hd with rfl | rfl
    · simpa only [div_one] using repairAt.direct S hs φ h
    · have hg : 2 ≤ Fintype.card (LocalTable Order) := by
        rw [table_count]
        unfold Order characteristic
        decide
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        repairAt.uniform (letter Order) forty_generators mark_count.le hg S φ h
  obtain ⟨ρ,hρ⟩ := single T hT (by unfold errorSum; omega)
  obtain ⟨σ,hσ⟩ := single U hU (by unfold errorSum; omega)
  obtain ⟨τ,hτ⟩ := single V hV (by unfold errorSum; omega)
  exact ⟨ρ,σ,τ,hρ,hσ,hτ⟩

theorem chosen_repair_energy [NeZero d] (h : Links T U V) (hT : T 1 = 1) (hU : U 1 = 1)
    (hV : V 1 = 1) (φ : ℂ ≃+* ℂ) (hd : δ = (errorSum T U V:ℝ) ∨
      δ = 242 * (errorSum T U V:ℝ) / Fintype.card (LocalTable Order)) :
    ∃ ρ σ τ, repairAt T φ ρ δ ∧ repairAt U φ σ δ ∧ repairAt V φ τ δ ∧
      ∀ η : ℝ, 0 < η →
        let chosen := fun A B C => Admissible ρ A ∧ Admissible σ B ∧ Admissible τ C ∧
          metricLoss A B C ≤ sInf {x | ∃ X Y Z, Admissible ρ X ∧ Admissible σ Y ∧
            Admissible τ Z ∧ metricLoss X Y Z = x} + η/2
        (∃ A B C, chosen A B C) ∧ ∀ A B C, chosen A B C →
          energy A B + energy B C + energy C A ≤ 2^42 * (δ+η) := by
  obtain ⟨ρ,σ,τ,hρ,hσ,hτ⟩ := repair_options hT hU hV φ hd
  have hδ : 0 ≤ δ := by rcases hd with rfl | rfl <;> positivity
  refine ⟨ρ,σ,τ,hρ,hσ,hτ,fun η he => ⟨metricLoss_near ρ σ τ he,?_⟩⟩
  rintro A B C ⟨ha,hb,hc,hx⟩
  exact (central_pair (p := Order)).chosen_forms characteristic_prime root_count
    characteristic_bound hδ he (hρ.overlap hσ h.1) (hσ.overlap hτ h.2.1)
    (hτ.overlap hρ h.2.2) ha hb hc hx

end BoundaryDomains.RootTable
