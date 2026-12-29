import Paper.Bounds.Congruence.OrthogonalApproximation
import Theoretical.Bounds.CongruenceSeries.RotationTuple
import Theoretical.Bounds.CongruenceSeries.TraceContinuous
import Theoretical.Bounds.CongruenceSeries.RepeatDefect

/-! # Approximating an arbitrary tuple without changing the energy normalization -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem closed_energy [Fintype V] (G : V → V → Prop) (hp : p.Prime)
    (hk : 0 < k) (hs : 5 ≤ s) (z y : ℝ)
    (h : ∀ f : Letter V b k → Mat s, (∀ i, f i ∈ level p (2*k) s) →
      y ≤ hsSquare (defect G (cells (signs f))) / z)
    (f : Letter V b k → Mat s) (hf : ∀ i, rotation (f i)) :
    y ≤ hsSquare (defect G (cells (signs f))) / z := by
  let L := Set.univ.pi fun _ : Letter V b k => level p (2*k) s
  have he : f ∈ closure L := by
    unfold L
    rw [closure_pi_set]
    exact fun i _ => orthogonal_approximation hp (by omega) hs (hf i)
  have hc : IsClosed {g : Letter V b k → Mat s |
      y ≤ hsSquare (defect G (cells (signs g))) / z} :=
    isClosed_le continuous_const ((energy_continuous G).div_const z)
  exact closure_minimal (fun g (hg : g ∈ L) => h g (fun i => hg i (Set.mem_univ i))) hc he

theorem local_energy [Fintype V] (G : V → V → Prop) (hp : p.Prime)
    (hk : 0 < k) (hs : 0 < s) (z y : ℝ)
    (h : ∀ Z : Cells V b k (s*6), Admissible .rational Z →
      localized p (shrink k (defect G Z)) → y ≤ hsSquare (defect G Z) / z)
    {Z : Cells V b k s} (hz : Admissible .real Z) :
    y ≤ hsSquare (defect G Z) / z := by
  obtain ⟨D,hd,rfl⟩ := choose_letters hz
  obtain ⟨f,hf,he⟩ := rotation_tuple hd
  have H := closed_energy G hp hk (show 5 ≤ s*6 by omega) z y
    (fun g hg => h _ (cells_admissible (signs_feasible hp hg))
      (local_defect G hk (mod_cells hg))) f hf
  rw [he,cells_repeat,defect_repeat,energy_repeat (by decide)] at H
  exact H

end BoundaryDomains.Bounds.Capacity
