import Theoretical.Bounds.FrameRounding.CertifiedPlane
import Paper.Bounds.JointBudgets.GridSchedule

/-! # A common clearing integer for the table obtained from approximate input columns -/

noncomputable section
namespace BoundaryDomains.Bounds.ApproximateFrame

open Matrix Finset GridCost
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r N : ℕ} {A B : Block ℂ d r} {P : Square d} {h z : ℝ}

theorem approximate_table {V : Type} [Fintype V] {E : V → V → Prop}
    {T : Table V d} (hd : 0 < d) (hh : 0 < h) (ht : h ≤ 1) (hp : Fits .real E z T)
    (A B : ∀ v, Block ℂ d (T v).rank) (ha : ∀ v, (A v)ᴴ*A v = 1)
    (hv : ∀ v, A v*(A v)ᴴ = T v) (hB : ∀ v, Entries .real (B v)) :
    let N := ⌈16*(d:ℝ)/h⌉₊
    let Q := fun v => columnProjection (integral (rounded N (B v)))
    (∀ v i j, ‖A v i j-B v i j‖ ≤ 1/(4*(N:ℝ))) →
      Fits .rational E (z+h/4) Q ∧
      (∀ v, (Q v).rank = (T v).rank) ∧ (∀ v, ‖T v-Q v‖ ≤ h/8) ∧
      ∃ b ≤ JointBudget.allowance (Fintype.card V) d h, Clears b Q := by
  intro N Q he
  have hn : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hN : 16*(d:ℝ) ≤ N*h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hf (v) := certified_plane hh ht hn hN (hp.proj v) (ha v) (hv v) (hB v) (he v)
  choose b hb hs hc using fun v => (hf v).2.2.2.2
  refine ⟨⟨fun v => (hf v).1,fun v => (hf v).2.1,?_⟩,fun v => (hf v).2.2.1,
    fun v => (hf v).2.2.2.1,∏ v, b v,?_,prod_pos (fun v _ => hb v),?_⟩
  · intro u v huv
    have hg := GridCost.product_error (hp.proj u) (hf v).1
      (hf u).2.2.2.1 (hf v).2.2.2.1
    rw [norm_sub_rev] at hg
    change ‖Q u*Q v-T u*T v‖ ≤ h/4 at hg
    linarith [norm_sub_norm_le (Q u*Q v) (T u*T v),hp.edge u v huv]
  · have hq (v : V) : b v ≤ (2*N)^(2*d) := by
      have hr : (T v).rank ≤ d := (rank_le_card_height _).trans_eq (Fintype.card_fin _)
      exact (hs v).trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hr))
    refine (prod_le_prod (fun v (_ : v ∈ (univ : Finset V)) => hq v)).trans ?_
    rw [prod_const,card_univ,← pow_mul,show 2*d*Fintype.card V = 2*Fintype.card V*d by ring]
    exact le_rfl
  · intro v i j
    obtain ⟨a,ha⟩ := hc v i j
    obtain ⟨k,hk⟩ := dvd_prod_of_mem b (mem_univ v)
    refine ⟨(k:ℤ)*a,?_⟩
    rw [hk]
    push_cast
    change (b v:ℂ) * Q v i j = (a:ℂ) at ha
    rw [← ha]
    ring

end BoundaryDomains.Bounds.ApproximateFrame
