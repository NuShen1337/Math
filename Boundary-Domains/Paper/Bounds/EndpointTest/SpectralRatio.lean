import Theoretical.Bounds.EndpointTest.CutEstimate
import Paper.Bounds.KernelPacking.LocalCut
import Paper.Bounds.EdgeCapacity.DecodeCompression
import Theoretical.Foundations.Tables.Endpoints

/-! # A fixed tolerance separates every trace from zero above capacity -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem trace_barrier [Fintype V] [Nonempty V] (h : Setup G b k n t)
    (hb : 0 < b) (hk : 0 < k) (he : 0 < η)
    (ha : (k : ℝ)*Real.sqrt η < 1/2)
    (hz : 4*(Fintype.card V : ℝ)*b^2*k*Real.sqrt η ≤ x)
    (hm : Measured F G b k n t p P) :
    η^2 * ((k : ℝ)/b-envelope .complex G x) / ((k : ℝ)/b) / ((t+2 : ℝ)*k^2) ≤ mass P := by
  obtain ⟨s,Z,hs,_,_,_,hf⟩ := decode_compression h hk hm
  obtain ⟨R,hr,hv⟩ := small_spectrum G Z hb hs he.le ha
  rw [hf]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pay_missing hs _ _ (by positivity)
  exact hv.trans ((hr.le_envelope hs).trans (envelope_mono _ _ (by positivity) hz))

theorem recover_soft [Fintype V] [Nonempty V] (h : Setup G b k n t)
    (hb : 0 < b) (hk : 0 < k) (hn : (traceSet F G b k n t p).Nonempty)
    (hz : sInf (traceSet F G b k n t p) = 0) :
    (k : ℝ)/b ≤ soft .complex G := by
  apply le_soft
  intro x hx
  obtain ⟨η,he,ha,hx'⟩ := small_cut b k (Fintype.card V) hx
  by_contra! hlt
  have hu : η^2 * ((k : ℝ)/b-envelope .complex G x) / ((k : ℝ)/b) / ((t+2 : ℝ)*k^2) ≤ 0 := by
    rw [← hz]
    apply le_csInf hn
    rintro _ ⟨d,P,hm,rfl⟩
    exact trace_barrier h hb hk he ha hx' hm
  exact (not_lt_of_ge hu) (by have : 0 < (k : ℝ)/b-envelope .complex G x := sub_pos.mpr hlt; positivity)

end BoundaryDomains.Bounds.Capacity
