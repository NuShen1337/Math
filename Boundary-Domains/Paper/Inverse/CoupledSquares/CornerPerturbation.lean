import Paper.Inverse.CoupledSquares.ReadRows

/-! # All the estimates for one choice of context resolutions and exact signs -/

noncomputable section
namespace BoundaryDomains.Coupled

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Forms Reader Pauli
open scoped Matrix Matrix.Norms.L2Operator
variable {d r : ℕ} {z : ℝ} {F : Coeff}

theorem corner_distance (hr : 0 < r) (hd : 0 < d) (hz : 0 ≤ z)
    (ht : (r:ℝ)^2*z ≤ 1/1000000) {U : Table (Node r) d}
    (h : Fits F (graph r).Adj z U) (he : (quota r:ℝ) ≤ score U) :
    ∃ (T : Family r d) (Y : Table ((Fin r × Bool) × Bool) d),
      (∀ q, Resolution 1 (T q)) ∧ (∀ q a, ‖U (q,a) - T q a‖ ≤ 20*z) ∧
      Consistent T (656*z) ∧ Approx partner (30000*z) (extract T) ∧
      (∀ i, Symmetry 1 (Y i)) ∧ (∀ i, FixedAt partner Y i) ∧
      ∀ i, ‖extract T i - Y i‖ ≤ 8*(r:ℝ)*(30000*z) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  have hw := small_tolerance hr hz ht
  choose T hT hu using fun q => answer_resolution (row_fits h q) hz hw (full_rows h hd hz hw he q)
  have hs := read_consistent h hz hT hu
  have ha := extracted hT hs hz
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ht' : (r:ℝ)*z ≤ 1/1000000 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : (r:ℝ) ≤ r^2) hz).trans ht
  have hb : z ≤ 1/1000000 := (le_mul_of_one_le_left hz hr').trans ht'
  have hsize : (Fintype.card ((Fin r × Bool) × Bool) : ℝ) = 4*r := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    ring
  obtain ⟨Y,hy,hf,hc⟩ := exact_signs partner_symmetric partner_self ha
    (by positivity) (by linarith) (by rw [hsize]; linarith)
  refine ⟨T,Y,hT,hu,hs,ha,hy,hf,fun i => (hc i).trans_eq ?_⟩
  rw [hsize]
  ring

end BoundaryDomains.Coupled
