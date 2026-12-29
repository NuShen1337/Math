import Statement.Bounds.FlowLimits.OrderAtTime
import Paper.Bounds.FlowLimits.Paths
import Theoretical.Bounds.StabilityFlow.RankStep

/-! # A strict witness gives an observation in the same order, and every observation pays the rank step -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

variable {q : ℕ} {η : ℝ}

theorem observe_strict (hx : 0 < x) (ht : 0 ≤ T) (h : Reaches .complex E 0 x d) :
    d ∈ observing E T x := by
  obtain ⟨hd,P,hp,he⟩ := h
  obtain ⟨v,hv,hs⟩ := start_run hp hd (rank_of_positive_score (hx.trans_le he))
  exact ⟨v,hv,he.trans (hs T ht)⟩

theorem least_observes (hx : 0 < x) (ht : 0 ≤ T) (h : Reaches .complex E 0 x d) :
    leastOrder E T x ∈ observing E T x ∧ leastOrder E T x ≤ d := by
  have hh := observe_strict hx ht h
  exact ⟨Nat.sInf_mem ⟨_,hh⟩,Nat.sInf_le hh⟩

theorem cap_below (hd : 0 < d) (hz : 0 ≤ z)
    (h : ∀ m, 0 < m → m ≤ d → ¬ Reaches .complex E z q m) :
    capped .complex E d z ≤ (q:ℝ)-1/d := by
  refine capped_le hd fun m hm hb => (rank_barrier hm hz (h m hm hb)).trans ?_
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hb)) _

theorem order_barrier (hη : 0 < η) (ht : 0 < T) (hz : 0 < z)
    (hl : Real.log (1+1/z)/T ≤ η)
    (h : ∀ m, Reaches .complex E z q m → 1/η < (m:ℝ))
    (hv : d ∈ observing E T (q-η)) : 1/(2*η) ≤ (d:ℝ) := by
  obtain ⟨v,rfl,hv⟩ := hv
  by_contra! hb
  have hc := cap_below (q := q) (E := E) (z := z) v.order_pos hz.le (by
    intro m _ hm hm'
    have hf : (m:ℝ) ≤ v.order := by exact_mod_cast hm
    have hg := one_div_le_one_div_of_le hη (by linarith : η ≤ 2*η)
    exact (h m hm').not_ge (hf.trans (hb.le.trans hg)))
  have he := hv.trans (v.upper le_rfl hz ht)
  have hd : 0 < (v.order:ℝ) := Nat.cast_pos.mpr v.order_pos
  have hf : 2*η < 1/(v.order:ℝ) := by
    rw [lt_div_iff₀ hd,mul_comm]
    exact (lt_div_iff₀ (by positivity : (0:ℝ)<2*η)).mp hb
  linarith

end BoundaryDomains.Bounds.Flow
