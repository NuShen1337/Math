import Theoretical.Foundations.GroupActions.Average
import Theoretical.Foundations.RankObstruction.MetricWord

/-! # Normalization of a local invariant problem -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

theorem transport_apply (ρ : G →* Sq d) {J : Sq d} (hJ : IsUnit J) (g : G) :
    transport ρ hJ g = J⁻¹*ρ g*J := by
  rfl

theorem transported_isometric {ρ : G →* Sq d} {A J : Sq d} (ha : Invariant ρ A)
    (hJ : IsUnit J) (he : pull J A = 1) : Isometric (transport ρ hJ) := by
  intro g
  rw [← he,transport_apply]
  exact invariant_change hJ (ha g)

theorem pull_inverse {J : Sq d} (hJ : IsUnit J) (A : Sq d) :
    pull J (pull J⁻¹ A) = A := by
  rw [← pull_mul,Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hJ)]
  simp [pull]

theorem admissible_undo {ρ : G →* Sq d} {J D : Sq d} (hJ : IsUnit J)
    (h : Admissible (transport ρ hJ) D) : Admissible ρ (pull J⁻¹ D) := by
  have hj := (isUnit_iff_isUnit_det _).mp hJ
  have hi : IsUnit J⁻¹ := (IsUnit.mul_iff.mp
    (show IsUnit (J⁻¹*J) by rw [Matrix.nonsing_inv_mul _ hj]; exact isUnit_one)).1
  refine ⟨pull_positive hi h.1,fun g => ?_⟩
  have he : J⁻¹ * ρ g = transport ρ hJ g * J⁻¹ := by
    rw [transport_apply,Matrix.mul_assoc _ J J⁻¹,
      Matrix.mul_nonsing_inv _ hj,Matrix.mul_one]
  rw [← pull_mul,he,pull_mul,h.2]

theorem nearAt_transport {ρ : G →* Sq d} {J A B C : Sq d} {ε : ℝ}
    (hJ : IsUnit J) (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef)
    (h : NearAt ρ A B C ε) :
    NearAt (transport ρ hJ) (pull J A) (pull J B) (pull J C) ε := by
  intro D hd
  have hv := admissible_undo hJ hd
  have hl (X Y : Sq d) (hx : X.PosDef) (hy : Y.PosDef) :
      pairLoss (pull J X) (pull J Y) = pairLoss X Y := pairLoss_congr hJ hx hy
  have ht := h _ hv
  rw [hl _ _ hA hB,hl _ _ hA hC,← pull_inverse hJ D,hl _ _ hv.1 hB,hl _ _ hv.1 hC]
  exact ht

theorem offset_diagonal (U : Frame d) {a : Fin d → ℝ} (ha : ∀ k, 0 < a k) :
    offset (resolve U a) = resolve U (fun k => (a k-1)/(1+a k)) := by
  rw [offset,← resolve_one U,resolve_add,resolve_inverse _ (fun k => by linarith [ha k]),
    resolve_sub,resolve_sub]
  congr 1
  ext k
  have hp : 0 < 1+a k := by linarith [ha k]
  field_simp
  ring

theorem offset_bounds [NeZero d] {A : Sq d} (hA : A.PosDef) :
    (offset A).IsHermitian ∧ ‖offset A‖ ≤ 1 ∧ trSquare (offset A) = energy 1 A := by
  let U := hA.1.eigenvectorUnitary
  let a := hA.1.eigenvalues
  have ha : A = resolve U a := hA.1.spectral_theorem
  have hp (k : Fin d) : 0 < a k := hA.eigenvalues_pos k
  rw [ha,offset_diagonal _ hp]
  refine ⟨resolve_star _ _,resolve_norm _ _ zero_le_one (fun k => ?_),?_⟩
  · have h : 0 < 1+a k := by linarith [hp k]
    rw [abs_div,abs_of_pos h,div_le_one h,abs_le]
    constructor <;> linarith [hp k]
  · rw [trSquare,resolve_mul,resolve_trace,energy_diagonal _ hp]
    simp only [sq]

theorem nearAt_square [NeZero d] [Fintype G] {ρ : G →* Sq d} {B C : Sq d} {ε : ℝ}
    (hρ : Isometric ρ) (hB : B.PosDef) (hC : C.PosDef) (hne : NearAt ρ 1 B C ε) :
    trSquare (average ρ (offset B + offset C)) ≤ 32*ε := by
  let H := average ρ (offset B + offset C)
  obtain ⟨hb,hn,_⟩ := offset_bounds hB
  obtain ⟨hc,hm,_⟩ := offset_bounds hC
  have hh : H.IsHermitian := average_hermitian ρ (hb.add hc)
  have hw : ‖H‖ ≤ 2 := (average_norm hρ _).trans ((norm_add_le _ _).trans (by linarith))
  have he : Admissible ρ (stepForm H) := by
    refine ⟨(stepForm_bound hh hw).1,fun g => ?_⟩
    rw [stepForm,pull_add,pull_scale,hρ g,average_invariant ρ _ g]
  have hx := loss_drop hh hw hB hC (average_square hρ _)
  change trSquare H ≤ _
  linarith [hne _ he]

end BoundaryDomains.Forms
