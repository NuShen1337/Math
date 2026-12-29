import Theoretical.Foundations.Quantifiers.MidpointLoss
import Theoretical.Foundations.Quantifiers.NearEnergy

/-! # The chosen near minimizer controls all three relative energies -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ} {G : Type} [Group G]
variable {X : Type} [Group X] {i j : X →* G} {c : X → X →* G}
variable {ρ σ τ : G →* Sq d} {A B C : Sq d}

theorem metricLoss_bounded (ρ σ τ : G →* Sq d) :
    BddBelow {x | ∃ U V W, Admissible ρ U ∧ Admissible σ V ∧
      Admissible τ W ∧ metricLoss U V W = x} := by
  refine ⟨0,?_⟩
  rintro x ⟨U,V,W,hu,hv,hw,rfl⟩
  exact metricLoss_nonneg hu.1 hv.1 hw.1

theorem metricLoss_near [Fintype G] (ρ σ τ : G →* Sq d) {η : ℝ} (he : 0 < η) :
    ∃ A B C, Admissible ρ A ∧ Admissible σ B ∧ Admissible τ C ∧
      metricLoss A B C ≤ sInf {x | ∃ U V W, Admissible ρ U ∧ Admissible σ V ∧
        Admissible τ W ∧ metricLoss U V W = x} + η/2 := by
  let S : Set ℝ := {x | ∃ U V W, Admissible ρ U ∧ Admissible σ V ∧
    Admissible τ W ∧ metricLoss U V W = x}
  obtain ⟨A,hA⟩ := exists_admissible ρ
  obtain ⟨B,hB⟩ := exists_admissible σ
  obtain ⟨C,hC⟩ := exists_admissible τ
  have hs : S.Nonempty := ⟨_,A,B,C,hA,hB,hC,rfl⟩
  obtain ⟨_,⟨U,V,W,hu,hv,hw,rfl⟩,hx⟩ := exists_lt_of_csInf_lt hs
    (show sInf S < sInf S + η/2 from lt_add_of_pos_right _ (half_pos he))
  exact ⟨U,V,W,hu,hv,hw,hx.le⟩

theorem near_totalLoss_of_metricLoss {η : ℝ}
    (ha : Admissible ρ A) (hb : Admissible σ B) (hk : Admissible τ C)
    (hx : metricLoss A B C ≤ sInf {x | ∃ U V W, Admissible ρ U ∧ Admissible σ V ∧
      Admissible τ W ∧ metricLoss U V W = x} + η/2) :
    totalLoss A B C ≤ sInf {x | ∃ U V W, Admissible ρ U ∧ Admissible σ V ∧
      Admissible τ W ∧ totalLoss U V W = x} + η/2 := by
  let S : Set ℝ := {x | ∃ U V W, Admissible ρ U ∧ Admissible σ V ∧
    Admissible τ W ∧ metricLoss U V W = x}
  let T : Set ℝ := {x | ∃ U V W, Admissible ρ U ∧ Admissible σ V ∧
    Admissible τ W ∧ totalLoss U V W = x}
  have h : sInf S + 3*d*Real.log 2 ≤ sInf T := by
    refine le_csInf (show T.Nonempty from ⟨_,A,B,C,ha,hb,hk,rfl⟩) ?_
    rintro x ⟨U,V,W,hu,hv,hw,rfl⟩
    have hm := csInf_le (metricLoss_bounded ρ σ τ)
      (show metricLoss U V W ∈ S from ⟨U,V,W,hu,hv,hw,rfl⟩)
    rw [metricLoss_eq hu.1 hv.1 hw.1] at hm
    exact le_sub_iff_add_le.mp hm
  change metricLoss A B C ≤ sInf S + η/2 at hx
  rw [metricLoss_eq ha.1 hb.1 hk.1] at hx
  change totalLoss A B C ≤ sInf T + η/2
  linarith

variable [Fintype G] [Fintype X] [NeZero d]

theorem CentralPair.chosen_forms (hc : CentralPair i j c)
    {p m : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p^m) (hbnd : 46080^2 ≤ p)
    {δ η : ℝ} (hd : 0 ≤ δ) (he : 0 < η)
    (ht : Adjacent i j ρ σ δ) (hu : Adjacent i j σ τ δ) (hv : Adjacent i j τ ρ δ)
    (ha : Admissible ρ A) (hb : Admissible σ B) (hk : Admissible τ C)
    (hx : metricLoss A B C ≤ sInf {x | ∃ U V W, Admissible ρ U ∧ Admissible σ V ∧
      Admissible τ W ∧ metricLoss U V W = x} + η/2) :
    energy A B + energy B C + energy C A ≤ 2^42*(δ+η) := by
  exact hc.energy_of_near_minimum hp hn hbnd hd he ht hu hv ha hb hk
    (near_totalLoss_of_metricLoss ha hb hk hx)

end BoundaryDomains.Forms
