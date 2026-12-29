import Theoretical.Bounds.Placement.RationalGram
import Theoretical.Bounds.Placement.AxisMask

/-! # A rational realization of the two prescribed Gram blocks -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem rational_pair [Fintype I] (e : I × Fin s ≃ Fin d) (a : Fin 7 ↪ I)
    (hr : 16*k+5 < r) (T : Finset (Fin s)) :
    ∃ B : Block ℂ d s, Entries .rational B ∧
      Bᴴ*B = ((r^2+1 : ℕ) : ℂ) • (1 : Square s) ∧
      ((r:ℂ) • tag e (a 0))ᴴ*B = (16 : ℂ) • gapBlock k T := by
  obtain ⟨f,hf,h₀,hg⟩ := seven_coefficients T hr
  let Z := fun i => tag e (a i)
  have ht := tag_box e .rational
  have hz (i j : Fin 7) : (Z i)ᴴ * Z j = if i = j then 1 else 0 := by
    simp only [Z,ht.gram,a.injective.eq_iff]
  refine ⟨pack Z f,Entries.sum univ (fun i _ => (ht.field _).mul (hf i)),
    (restricted_gram hz f).trans hg,?_⟩
  change ((r:ℂ) • Z (0 : Fin 7))ᴴ * pack Z f = (16 : ℂ) • gapBlock k T
  rw [conjTranspose_smul,star_natCast,Matrix.smul_mul,restricted_coord hz,h₀]

theorem shrink_gap (hk : 0 < k) (T : Finset (Fin s)) :
    normalizedSquare k (gapBlock k T) = 1-mask T := by
  have hh := Residual.complement (mask_proj T)
  have hs : shrink k (gapBlock k T) = 1-mask T := by
    rw [shrink,gapBlock,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀]
    exact_mod_cast hk.ne'
  rw [normalizedSquare,hs,hh.hermitian,hh.idem]

theorem placed_gap (e : I × Fin s ≃ Fin d) (a : I) (hr : 0 < r) (hk : 0 < k)
    (T : Finset (Fin s)) (he : ((r:ℂ) • tag e a)ᴴ*B = (16 : ℂ) • gapBlock k T) :
    coordinate (compress (r^2) k (flat (r^2) ((r:ℂ) • tag e a)) (flat (r^2+1) B)) := by
  rw [compression_gram (by positivity) hk he,square_column hr,shrink_gap hk]
  apply coordinate_axis
  refine ⟨Tᶜ,?_⟩
  ext i j
  by_cases h : i = j
  · subst j;by_cases hi : i ∈ T <;> simp [mask,hi]
  · simp [mask,h]

theorem gap_rank (hs : 0 < s) (hk : 0 < k) (T : Finset (Fin s)) :
    rankValue (gapBlock k T) = 1 - (T.card : ℝ) / s := by
  have he := Residual.complement_rank (mask_proj T)
  rw [mask_rank] at he
  have h : (T.card : ℝ) + (1-mask T).rank = (s:ℝ) := by exact_mod_cast he
  rw [rankValue,gapBlock,← Nat.cast_smul_eq_nsmul ℂ,rank_scale _ (by exact_mod_cast hk.ne')]
  field_simp
  linarith

end BoundaryDomains.Bounds.Capacity
