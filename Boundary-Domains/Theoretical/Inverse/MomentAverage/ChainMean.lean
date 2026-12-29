import Theoretical.Inverse.MomentAverage.MeanBracket

/-! # One cyclic mean controls the sum of a full chain -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open BoundaryDomains.Moment
open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B P Q X Y V W : R} {m n : ℕ}

theorem FiniteFactor.chain_mean (F : FiniteFactor τ)
    (hn : 0 < n) {P : ℕ → R} (hp : ∀ i, IsStarProjection (P i)) (hc : Antitone P) :
    ∃ (W : R) (a : ℝ), W ∈ unitary R ∧
      a • (1:R) ≤ orbit n (∑ i ∈ range n, P i) W ∧
      orbit n (∑ i ∈ range n, P i) W ≤ (a+1) • (1:R) := by
  let : NeZero n := ⟨hn.ne'⟩
  let s := (range n).image P
  have hs : ∀ A ∈ s, IsStarProjection A := by
    intro A ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hp i
  have hl : ∀ A ∈ s, ∀ B ∈ s, A ≤ B ∨ B ≤ A := by
    intro A ha B hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact (le_total j i).imp (fun h => hc h) (fun h => hc h)
  obtain ⟨D,hh⟩ := F.grid_chain hn s hs hl
  obtain ⟨W,hw,he⟩ := D.shift_unitary F
  choose! c ht using fun i (hi : i ∈ range n) =>
    D.trap F he (hp i) (hh _ (mem_image_of_mem P hi))
  refine ⟨W,∑ i ∈ range n, c i,hw,?_⟩
  rw [orbit_sum]
  constructor
  · rw [sum_smul]
    exact sum_le_sum fun _ hi => (ht _ hi).1
  · have eq : (∑ i ∈ range n, (c i + 1/(n:ℝ))) = (∑ i ∈ range n, c i)+1 := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one_div,
        div_self (by positivity : (n:ℝ) ≠ 0)]
    rw [← eq,sum_smul]
    exact sum_le_sum fun _ hi => (ht _ hi).2

end BoundaryDomains.Tracial
