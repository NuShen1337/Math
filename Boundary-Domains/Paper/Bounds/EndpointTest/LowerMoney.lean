import Theoretical.Bounds.EndpointTest.RankBound
import Paper.Bounds.EdgeCapacity.DecodeCompression
import Paper.Bounds.KernelPacking.KernelStrict

/-! # Every measured compression pays the kernel lower bound -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem lower_rank [Fintype V] (h : Setup G b k n t) (hb : 0 < b) (hk : 0 < k)
    (ha : Measured F G b k n t p P) : benchmark F G b k t ≤ rankValue P := by
  obtain ⟨s,Z,hs,_,hz,hr,_⟩ := decode_compression h hk ha
  rw [hr]
  exact benchmark_le hb hk hs (kernel_strict G hb hs hz)

end BoundaryDomains.Bounds.Capacity
