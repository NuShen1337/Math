import Theoretical.Inverse.Forms.FactorScalar
import Theoretical.Inverse.Forms.RepeatMap
import Theoretical.Foundations.Coefficients.Pivot

/-! # A factor with exactly the amplified support rank -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Module
open scoped Matrix ComplexOrder

variable {d k m n r : ℕ} {F : Coeff} {A B X : Square d} {u v : Fin d → ℂ} {a : ℂ}

theorem one_term (hv : ∀ i, F.admits (v i)) (hf : F.admits a) (ha : 0 ≤ a) :
    let k := copies F
    ∃ Y : Block ℂ k (d*k), (∀ i j, F.admits (Y i j)) ∧
      Yᴴ*Y = amplify k (a • vecMulVec v (star v)) := by
  let k := copies F
  obtain ⟨L,hL,hg⟩ := length_block hf ha
  let Y : Block ℂ k (d*k) := Matrix.of fun i j =>
    star (v (finProdFinEquiv.symm j).1) * L i (finProdFinEquiv.symm j).2
  have he (i : Fin k) (j : Fin d) (s : Fin k) :
      Y i (finProdFinEquiv (j,s)) = star (v j) * L i s := by
    simp only [Y,of_apply,Equiv.symm_apply_apply]
  refine ⟨Y,fun _ _ => Coeff.mul (Coeff.conj (hv _)) (hL _ _),?_⟩
  change _ = repeatMap k _
  ext i j
  obtain ⟨⟨i,s⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j,t⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [repeat_entry]
  calc
    _ = v i * star (v j) * (Lᴴ*L) s t := by
      simp only [Matrix.mul_apply,conjTranspose_apply,he,star_mul,star_star,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = _ := by
      rw [hg,Matrix.smul_apply,Matrix.one_apply]
      split <;> simp [vecMulVec_apply]
      ring

theorem gram_factor (ha : A.PosSemidef) (hf : ∀ i j, F.admits (A i j)) :
    let k := copies F
    ∃ Y : Block ℂ (A.rank*k) (d*k), (∀ i j, F.admits (Y i j)) ∧ Yᴴ*Y = amplify k A := by
  induction A using (measure (fun X : Square d => X.rank)).wf.induction with
  | h A ih =>
  by_cases h : A = 0
  · subst A
    exact ⟨0,fun _ _ => F.zero,by simp⟩
  obtain ⟨a,v,B,hn,hfa,hfv,hb,hfb,hr,he⟩ := pivot ha h hf
  obtain ⟨X,hX,hg⟩ := ih B (show B.rank < A.rank from by omega) hb hfb
  obtain ⟨Z,hZ,hz⟩ := one_term hfv hfa hn
  obtain ⟨Y,hY,hy⟩ := stack_rows hX hZ
  rw [hg,hz,← map_add,← he] at hy
  dsimp only
  rw [← hr,Nat.add_mul,Nat.one_mul]
  exact ⟨Y,hY,hy⟩


end BoundaryDomains.Factor
