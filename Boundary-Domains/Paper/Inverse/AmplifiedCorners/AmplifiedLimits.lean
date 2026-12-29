import Theoretical.Inverse.AmplifiedCorners.BlockBounds
import Paper.Inverse.FiniteTrace.SourceFactor

/-! # Changing the index filter and transporting the normalized trace -/

noncomputable section
namespace BoundaryDomains.Tracial.Blocks

open Matrix Finset Filter Topology Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k n : ℕ}

theorem larger_orders (hk : 0 < k) {w : Ultrafilter ℕ} (hw : (w : Filter ℕ) ≤ atTop) :
    (↑(w.map (fun n => k*n)) : Filter ℕ) ≤ atTop := by
  rw [Ultrafilter.coe_map]
  exact tendsto_atTop_mono (f := id) (fun n => by
    simpa using Nat.mul_le_mul_right n (show 1 ≤ k from hk)) (tendsto_id.mono_left hw)

theorem mean_blocks (X : Panel k) (n : ℕ) :
    mean (atSize k n X) = (k : ℂ)⁻¹ * ∑ i, mean ((X i i).val n) := by
  simp only [mean,atSize_trace,Nat.cast_mul,← Finset.sum_div]
  rw [div_eq_mul_inv,mul_inv,div_eq_mul_inv]
  ring

theorem trace_blocks (w : Ultrafilter ℕ) {X : Panel k} {A : SeqMat}
    (h : ∀ n, A.val (k*n) = atSize k n X) :
    let v := w.map (fun n => k*n)
    tau v (quotient v A) = matrixTrace (tau w) (Fin k) ((quotient w).toRingHom.mapMatrix X) := by
  let v := w.map (fun n => k*n)
  have hv := (tau_limit v A).comp (show Tendsto (fun n => k*n) (w : Filter ℕ) v from
    by rw [show (v : Filter ℕ) = _ from Ultrafilter.coe_map _ _]; exact tendsto_map)
  have hw := (tendsto_finsetSum (s := (univ : Finset (Fin k)))
    fun i _ => tau_limit w (X i i)).const_mul (k : ℂ)⁻¹
  simp only [Function.comp_def,h,mean_blocks] at hv
  simp only [matrixTrace,Fintype.card_fin]
  exact tendsto_nhds_unique hv hw

theorem same_blocks (hk : 0 < k) {w : Ultrafilter ℕ} (hw : (w : Filter ℕ) ≤ atTop)
    {X Y : Panel k} {A B : SeqMat}
    (ha : ∀ n, A.val (k*n) = atSize k n X) (hb : ∀ n, B.val (k*n) = atSize k n Y)
    (he : (quotient w).toRingHom.mapMatrix X = (quotient w).toRingHom.mapMatrix Y) :
    let v := w.map (fun n => k*n)
    quotient v A = quotient v B := by
  let v := w.map (fun n => k*n)
  have hv := fixed_factor v (larger_orders hk hw)
  have hh (n : ℕ) : (star (A-B)*(A-B)).val (k*n) = atSize k n (star (X-Y)*(X-Y)) := by
    change star (A.val (k*n)-B.val (k*n)) * (A.val (k*n)-B.val (k*n)) = _
    rw [ha,hb,map_mul,atSize_star,map_sub]
  have ht := trace_blocks w hh
  have hz : tau w 0 = 0 := by simpa using (fixed_factor w hw).normalized 0
  dsimp only at ht ⊢
  conv_rhs at ht => rw [map_mul,map_sub,he,sub_self,mul_zero]
  rw [← sub_eq_zero,← map_sub,← hv.faithful,squareTwo,
    quotient_star,← map_mul,ht]
  simp [matrixTrace,hz]

end BoundaryDomains.Tracial.Blocks
