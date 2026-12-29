import Theoretical.Foundations.GroupActions.Normalize

/-! # A common nearly stationary triple for three finite representations -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

variable {K L : Type} [Group K] [Group L]

theorem pairLoss_comm (A B : Sq d) : pairLoss A B = pairLoss B A := by
  rw [pairLoss,pairLoss,add_comm A B,add_comm (logDet A)]

theorem totalLoss_nonnegative {A B C : Sq d} (ha : A.PosDef) (hb : B.PosDef) (hc : C.PosDef) :
    0 ≤ totalLoss A B C := by
  exact add_nonneg (add_nonneg (pairLoss_nonneg ha hb) (pairLoss_nonneg hb hc))
    (pairLoss_nonneg hc ha)

theorem common_near [Fintype G] [Fintype K] [Fintype L]
    (ρ : G →* Sq d) (σ : K →* Sq d) (τ : L →* Sq d) {ε : ℝ} (hε : 0 < ε) :
    ∃ A B C, Admissible ρ A ∧ Admissible σ B ∧ Admissible τ C ∧
      NearAt ρ A B C ε ∧ NearAt σ B C A ε ∧ NearAt τ C A B ε := by
  let S : Set ℝ := {x | ∃ A B C, Admissible ρ A ∧ Admissible σ B ∧
    Admissible τ C ∧ totalLoss A B C = x}
  obtain ⟨A₀,h₀⟩ := exists_admissible ρ
  obtain ⟨B₀,h₁⟩ := exists_admissible σ
  obtain ⟨C₀,h₂⟩ := exists_admissible τ
  have hn : S.Nonempty := ⟨_,A₀,B₀,C₀,h₀,h₁,h₂,rfl⟩
  have hl : BddBelow S := by
    refine ⟨0,?_⟩
    rintro x ⟨A,B,C,ha,hb,hc,rfl⟩
    exact totalLoss_nonnegative ha.1 hb.1 hc.1
  obtain ⟨x,⟨A,B,C,ha,hb,hc,rfl⟩,hx⟩ := exists_lt_of_csInf_lt hn
    (show sInf S < sInf S + ε by linarith)
  refine ⟨A,B,C,ha,hb,hc,?_,?_,?_⟩
  · intro D hD
    have hp := csInf_le hl (show totalLoss D B C ∈ S from ⟨D,B,C,hD,hb,hc,rfl⟩)
    unfold totalLoss at hx hp
    rw [pairLoss_comm A C,pairLoss_comm D C]
    linarith
  · intro D hD
    have hp := csInf_le hl (show totalLoss A D C ∈ S from ⟨A,D,C,ha,hD,hc,rfl⟩)
    unfold totalLoss at hx hp
    rw [pairLoss_comm B A,pairLoss_comm D A]
    linarith
  · intro D hD
    have hp := csInf_le hl (show totalLoss A B D ∈ S from ⟨A,B,D,ha,hb,hD,rfl⟩)
    unfold totalLoss at hx hp
    rw [pairLoss_comm C B,pairLoss_comm D B]
    linarith

theorem nearAt_stationary [NeZero d] [Fintype G] {ρ : G →* Sq d} {A B C : Sq d} {η : ℝ}
    (ha : Admissible ρ A) (hb : B.PosDef) (hc : C.PosDef) (hn : NearAt ρ A B C (η/2)) :
    Stationary ρ A B C η := by
  intro J hJ he
  have ht := nearAt_transport hJ ha.1 hb hc hn
  rw [he] at ht
  have hl := nearAt_square (transported_isometric ha.2 hJ he)
    (pull_positive hJ hb) (pull_positive hJ hc) ht
  linarith

theorem stationary_triple [NeZero d] [Fintype G] [Fintype K] [Fintype L]
    (ρ : G →* Sq d) (σ : K →* Sq d) (τ : L →* Sq d) {η : ℝ} (he : 0 < η) :
    ∃ A B C, Admissible ρ A ∧ Admissible σ B ∧ Admissible τ C ∧
      Stationary ρ A B C η ∧ Stationary σ B C A η ∧ Stationary τ C A B η := by
  obtain ⟨A,B,C,ha,hb,hc,hk,hl,hm⟩ := common_near ρ σ τ (half_pos he)
  exact ⟨A,B,C,ha,hb,hc,nearAt_stationary ha hb.1 hc.1 hk,
    nearAt_stationary hb hc.1 ha.1 hl,nearAt_stationary hc ha.1 hb.1 hm⟩

end BoundaryDomains.Forms
