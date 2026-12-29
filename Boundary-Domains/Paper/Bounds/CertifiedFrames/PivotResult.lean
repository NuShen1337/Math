import Theoretical.Bounds.CertifiedFrames.PositiveSearch
import Paper.Bounds.Arithmetic.AlgElimination

/-! # Each positive pivot preserves algebraicity and removes one rank -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix Factor Spectral
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {d r j N : ℕ} {i : Fin d} {A : Grid d d} {B : Grid d r}
  {P : Square d} {C : Fin d → Fin d → Isolator.Data} {X : Block ℂ d r}

theorem no_pivot (hp : P.PosSemidef) (hr : P.rank = 0) : P = 0 := by
  by_contra hn
  obtain ⟨i,hi⟩ := pivot_index hp hn
  obtain ⟨hb,hc,hg⟩ := pivot_split hp hi
  have h := pivot_drop hb hi hc hg
  rw [hr] at h
  exact Nat.not_lt_zero _ h

theorem pivot_result (hp : P.PosSemidef) (hf : ∀ u v, RealAlg (P u v))
    (hi : 0 < P i i) :
    (residual P i).PosSemidef ∧
      (∀ u v, RealAlg (residual P i u v)) ∧ P.rank = (residual P i).rank + 1 := by
  let B := residual P i
  let T := (P i i)⁻¹ • vecMulVec (P.col i) (star (P.col i))
  obtain ⟨hb,hc,hg⟩ := pivot_split hp hi
  have hl : B.rank < P.rank := pivot_drop hb hi hc hg
  have he : P = B+T := (sub_add_cancel P T).symm
  have hf' : ∀ u v, RealAlg (B u v) := fun u v =>
    (hf u v).sub ((hf i i).inv.mul ((hf u i).mul (hf v i).conj))
  obtain ⟨X,hX,hx⟩ := alg_factor hb hf'
  obtain ⟨Z,hZ,hz⟩ := alg_row (v := P.col i) (hf i i).inv
    (inv_nonneg.mpr hi.le) (fun u => hf u i)
  obtain ⟨Y,_,hy⟩ := stack_algebraic hX hZ
  have hg' : Yᴴ*Y = P := by rw [hy,hx,hz]; exact he.symm
  have hh : P.rank ≤ B.rank+1 := by
    have hh := rank_mul_le_right Yᴴ Y
    rw [hg'] at hh
    exact hh.trans (Y.rank_le_card_height.trans_eq (Fintype.card_fin _))
  exact ⟨hb,hf',le_antisymm hh hl⟩

theorem root_square (hi : 0 < P i i) :
    let x : ℂ := Real.sqrt (((P i i).re)⁻¹)
    star x = x ∧ x*x = (P i i)⁻¹ := by
  obtain ⟨hp,he⟩ := Complex.pos_iff.mp hi
  refine ⟨by simp,?_⟩
  rw [← sq,← Complex.ofReal_pow,Real.sq_sqrt (inv_nonneg.mpr hp.le),
    Complex.ofReal_inv,real_entry he.symm]

theorem normalized_real (hf : ∀ u v, RealAlg (P u v)) (hi : 0 < P i i)
    (u : Fin d) : RealAlg (normalized P i u) := by
  have he := (root_square hi).2
  let x : ℂ := Real.sqrt (((P i i).re)⁻¹)
  have hx : RealAlg x := ⟨rfl,IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [sq,he]; exact (hf i i).inv.integral)⟩
  exact hx.mul (hf u i)

end BoundaryDomains.Bounds.FrameCode
