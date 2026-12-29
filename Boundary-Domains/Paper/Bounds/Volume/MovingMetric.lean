import Theoretical.Bounds.Volume.JacobiCorner
import Paper.Bounds.Flow.Dissipation

/-! # The two finite-time identities for ambient and column volumes -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

open intervalIntegral

theorem ambient_volume (hy : Transport Q X Y) (hT : 0 ≤ T)
    (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i))
    (he : ∀ t ≥ 0, ∀ i, (Q t i).rank = (P i).rank) :
    volume (metric (X T)) = (totalRank P:ℝ) * T := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) T, HasDerivAt
      (fun s => volume (metric (X s))) (totalRank P : ℝ) t := by
    rw [Set.uIcc_of_le hT]
    exact fun t ht => ambient_deriv hy ht.1 (hp t ht.1) (he t ht.1)
  have hh := integral_eq_sub_of_hasDerivAt (f' := fun _ => (totalRank P:ℝ)) hd
    intervalIntegrable_const
  have h0 : volume (metric (X 0)) = 0 := by simp [volume,metric,hy.start]
  rw [integral_const,sub_zero,smul_eq_mul,h0,sub_zero,mul_comm] at hh
  exact hh.symm

theorem column_volumes (h₀ : ∀ i, IsProjection (P i)) (hq : IsPath P Q)
    (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i)) (hy : Transport Q X Y)
    (hT : 0 < T) (hr : ∀ t ≥ 0, ∀ i, (Q t i).rank = (P i).rank)
    (hg : 0 < totalRank P) {W : Frames ℂ d r}
    (hw : Ortho W) (he : ∀ i, W i * (W i)ᴴ = P i) :
    ∑ i, volume (compressed (metric (X T)) (W i)) =
      (totalRank P:ℝ) * T * average P Q T := by
  let g := fun s => ∑ i, -volume ((Y s*W i)ᴴ*(Y s*W i))
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) T, HasDerivAt g ((totalRank P:ℝ) * value P (Q t)) t := by
    rw [Set.uIcc_of_le hT.le]
    exact fun t ht => sum_deriv h₀ hq hp hy ht.1 (hr t ht.1) hg hw he
  have hc : ContinuousOn (fun t => value P (Q t)) (Set.uIcc (0:ℝ) T) := by
    rw [Set.uIcc_of_le hT.le]
    exact fun t ht => (dissipates hq ht.1 (hp t ht.1)).continuousAt.continuousWithinAt
  have hi := integral_eq_sub_of_hasDerivAt (f' := fun t => (totalRank P:ℝ) * value P (Q t)) hd
    (continuousOn_const.mul hc).intervalIntegrable
  have h0 : g 0 = 0 := by
    unfold g
    apply sum_eq_zero
    intro i _
    simp [volume,hy.startInv,hw i]
  rw [h0,sub_zero,integral_const_mul] at hi
  have hf : ∑ i, volume (compressed (metric (X T)) (W i)) = g T := by
    refine sum_congr rfl fun i _ => ?_
    rw [corner_inverse (hy.reciprocal T hT.le),volume,log_inv]
    rfl
  rw [hf,← hi,average]
  field_simp

theorem two_volumes (h₀ : ∀ i, IsProjection (P i)) (hq : IsPath P Q)
    (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i))
    (hr : ∀ t ≥ 0, ∀ i, (Q t i).rank = (P i).rank)
    (hg : 0 < totalRank P) {W : Frames ℂ d r}
    (hw : Ortho W) (he : ∀ i, W i * (W i)ᴴ = P i) :
    ∃ X Y : ℝ → Square d, Transport Q X Y ∧ ∀ T > 0,
      volume (metric (X T)) = (totalRank P:ℝ) * T ∧
      ∑ i, volume (compressed (metric (X T)) (W i)) =
        (totalRank P:ℝ) * T * average P Q T := by
  obtain ⟨X,Y,hy⟩ := moving_solution hq hp
  exact ⟨X,Y,hy,fun T ht => ⟨ambient_volume hy ht.le hp hr,
    column_volumes h₀ hq hp hy ht hr hg hw he⟩⟩

end BoundaryDomains.Bounds.Flow
