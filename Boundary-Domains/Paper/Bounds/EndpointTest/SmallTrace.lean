import Paper.Bounds.EndpointTest.TraceComparison
import Paper.Bounds.EndpointTest.LowerMoney
import Theoretical.Bounds.EdgeValue.PositiveCorner
import Paper.Bounds.EdgeCorrection.HighCut
import Theoretical.Bounds.EdgeValue.PrincipalValue
import Paper.Bounds.OneTarget.KernelWitness

/-! # Small positive eigenvalues when the endpoints differ -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix MatrixOrder

theorem count_small_positive {d : ℕ} {P : Square d} (h : P.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    P.rank = Spectral.above h ε +
      (univ.filter fun i => 0 < h.isHermitian.eigenvalues i ∧ h.isHermitian.eigenvalues i ≤ ε).card := by
  let e := h.isHermitian.eigenvalues
  let U := univ.filter fun i => e i ≠ 0
  have hn (i : Fin d) : 0 ≤ e i := h.eigenvalues_nonneg i
  have he : U.filter (fun i => ε < e i) = univ.filter (fun i => ε < e i) := by
    ext i
    simp only [U,mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp fun hi => (hε.trans hi).ne'
  have hl : U.filter (fun i => ¬ ε < e i) = univ.filter (fun i => 0 < e i ∧ e i ≤ ε) := by
    ext i
    simp only [U,mem_filter,mem_univ,true_and,not_lt]
    rw [show 0 < e i ↔ e i ≠ 0 from (hn i).lt_iff_ne.trans ne_comm]
  have ht := card_filter_add_card_filter_not (s := U) (p := fun i => ε < e i)
  rw [he,hl] at ht
  exact (support_size h.isHermitian).trans ht.symm

theorem small_trace_large_rank {V : Type} [Fintype V] {G : V → V → Prop}
    {b k n t p : ℕ} {F : Coeff} (h : Setup G b k n t) (hb : 0 < b) (hk : 0 < k)
    (hp : p.Prime) (hs : strict F G < (k:ℝ)/b) (ha : (k:ℝ)/b ≤ soft .complex G)
    {ε : ℝ} (hε : 0 < ε) :
    let a := benchmark F G b k t
    0 < a ∧ ∃ (d : ℕ) (P : Square d) (hP : P.PosSemidef),
      Measured F G b k n t p P ∧ 0 < mass P ∧ mass P < ε * a / 2 ∧
      a ≤ rankValue P ∧ a / 2 <
        ((univ.filter fun i => 0 < hP.isHermitian.eigenvalues i ∧
          hP.isHermitian.eigenvalues i ≤ ε).card : ℝ) / d := by
  intro a
  have hpos : 0 < a := div_pos (lt_of_lt_of_le
    (sub_pos.mpr ((div_lt_one (by positivity : 0 < (k:ℝ)/b)).mpr hs)) (le_max_right _ _))
    (by positivity)
  have hex : ∃ (d : ℕ) (P : Square d), Measured F G b k n t p P ∧ mass P < ε*a/2 := by
    by_contra! hno
    exact (not_lt_of_ge (soft_trace h hb hk hp ha hno)) (by positivity)
  obtain ⟨d,P,hm,hl⟩ := hex
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr hm.1
  have hr : a ≤ rankValue P := lower_rank h hb hk hm
  have hP := measured_positive hm
  have hu0 (s : ℕ) (hs' : 0 < s) : optimum F G s 0 < (k:ℝ)/b := by
    obtain ⟨Q,hq,he⟩ := optimum_attained F G s (le_refl 0)
    exact (he.ge.trans (hq.le_envelope hs')).trans_lt hs
  refine ⟨hpos,d,P,hP,hm,trace_pos_of_missing h hb hk hu0 hm,hl,hr,?_⟩
  have hu := Spectral.trace_above hP ε
  rw [mass,div_lt_iff₀ hd] at hl
  have hx : (Spectral.above hP ε : ℝ) < a/2*d := by
    apply lt_of_mul_lt_mul_right _ hε.le
    linarith
  rw [rankValue,le_div_iff₀ hd,count_small_positive hP hε,Nat.cast_add] at hr
  rw [lt_div_iff₀ hd]
  linarith

end BoundaryDomains.Bounds.Capacity
