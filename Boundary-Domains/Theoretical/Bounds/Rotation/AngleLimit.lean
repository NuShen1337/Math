import Theoretical.Bounds.Rotation.LongStep

/-! # Arbitrarily close return rotations exclude a transverse component -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

theorem pulse_limit (he : e ⬝ᵥ e = 1) {n : ℕ → ℕ}
    (h : Tendsto (fun j => A^(n j)) atTop (𝓝 1)) :
    Tendsto (fun j => pulse A e (n j)) atTop (𝓝 1) := by
  have hc : Continuous (fun B : Mat s => e ⬝ᵥ (B *ᵥ e)) := by
    exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  simpa only [pulse,Function.comp_def,one_mulVec,he] using (hc.tendsto 1).comp h

theorem vanish_transverse (hp : p.Prime) (hm : 0 < m)
    (he : e ⬝ᵥ e = 1) (hw : e ⬝ᵥ w = 0)
    (hu : ∀ i, localAt p (e i)) (hv : ∀ i, localAt p (w i))
    (hs : suitable p (w ⬝ᵥ w)) (hy : maximizes p m e y) : w ⬝ᵥ y = 0 := by
  obtain ⟨k,hk,hk'⟩ := return_power hp.pos hm (local_turn he hw hu hv hs) (turn_orthogonal _ _)
  obtain ⟨n,hn,hr,ht⟩ := recurring_power hk hk'
  have ht' := pulse_limit he ht
  have hl := ((tendsto_const_nhds (x:=(1:ℝ))).add ht').mul_const ((w ⬝ᵥ y)^2)
  have hu' := (((tendsto_const_nhds (x:=(1:ℝ))).sub ht').mul_const
    (w ⬝ᵥ w)).mul_const ((e ⬝ᵥ y)^2)
  have := le_of_tendsto_of_tendsto' hl hu' (fun j => maximal_angle hp hs hy he hw (hn j) (hr j))
  nlinarith only [this]

end BoundaryDomains.Bounds.Congruence
