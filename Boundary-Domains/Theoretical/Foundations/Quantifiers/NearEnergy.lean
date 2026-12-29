import Theoretical.Foundations.Quantifiers.FixedMetric

/-! # Every near minimizer gives the same energy bound -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ} {G : Type} [Group G]
variable {X : Type} [Group X] {i j : X →* G} {c : X → X →* G}
variable {ρ σ τ : G →* Sq d} {A B C : Sq d}

theorem nearAt_of_totalLoss {η : ℝ}
    (ha : Admissible ρ A) (hb : Admissible σ B) (hk : Admissible τ C)
    (hx : totalLoss A B C ≤ sInf {x | ∃ U V W, Admissible ρ U ∧ Admissible σ V ∧
       Admissible τ W ∧ totalLoss U V W = x} + η/2) :
    NearAt ρ A B C (η/2) ∧ NearAt σ B C A (η/2) ∧ NearAt τ C A B (η/2) := by
  let S : Set ℝ := {x | ∃ U V W, Admissible ρ U ∧ Admissible σ V ∧
    Admissible τ W ∧ totalLoss U V W = x}
  have hl : BddBelow S := by
    refine ⟨0,?_⟩
    rintro x ⟨U,V,W,hu,hv,hw,rfl⟩
    exact totalLoss_nonnegative hu.1 hv.1 hw.1
  change totalLoss A B C ≤ sInf S + η/2 at hx
  refine ⟨?_,?_,?_⟩
  · intro D hD
    have hp := csInf_le hl (show totalLoss D B C ∈ S from ⟨D,B,C,hD,hb,hk,rfl⟩)
    unfold totalLoss at hx hp
    rw [pairLoss_comm A C,pairLoss_comm D C]
    linarith
  · intro D hD
    have hp := csInf_le hl (show totalLoss A D C ∈ S from ⟨A,D,C,ha,hD,hk,rfl⟩)
    unfold totalLoss at hx hp
    rw [pairLoss_comm B A,pairLoss_comm D A]
    linarith
  · intro D hD
    have hp := csInf_le hl (show totalLoss A B D ∈ S from ⟨A,B,D,ha,hb,hD,rfl⟩)
    unfold totalLoss at hx hp
    rw [pairLoss_comm C B,pairLoss_comm D B]
    linarith

variable [Fintype G] [Fintype X] [NeZero d]

theorem CentralPair.energy_of_near_minimum (hc : CentralPair i j c)
    {p m : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p^m) (hbnd : 46080^2 ≤ p)
    {δ η : ℝ} (hd : 0 ≤ δ) (he : 0 < η)
    (ht : Adjacent i j ρ σ δ) (hu : Adjacent i j σ τ δ) (hv : Adjacent i j τ ρ δ)
    (ha : Admissible ρ A) (hb : Admissible σ B) (hk : Admissible τ C)
    (hx : totalLoss A B C ≤ sInf {x | ∃ U V W, Admissible ρ U ∧ Admissible σ V ∧
       Admissible τ W ∧ totalLoss U V W = x} + η/2) :
    energy A B + energy B C + energy C A ≤ 2^42*(δ+η) := by
  obtain ⟨h1,h2,h3⟩ := nearAt_of_totalLoss ha hb hk hx
  exact hc.near_energy hp hn hbnd hd he ht hu hv ha hb hk h1 h2 h3

end BoundaryDomains.Forms
