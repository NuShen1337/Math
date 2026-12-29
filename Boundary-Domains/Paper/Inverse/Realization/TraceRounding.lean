import Theoretical.Inverse.Rounding.EffectTrace
import Paper.Inverse.Realization.PathRounding

/-! # Volume II, Lemma 30.1. The ceiling is applied to the total trace. -/

noncomputable section
namespace BoundaryDomains.Rounding

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d : ℕ} {A B C D E : Square d} {x y t u : ℝ}

open Forms

theorem diagonal_five (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ Y : Fin 5 → Square d, (∀ i, Effect (Y i)) ∧ ∑ i, Y i = 1+1+diagReal x ∧
      ∑ i, (Y i).rank ≤ 2*d+⌈∑ i, x i⌉₊ := by
  cases d with
  | zero =>
    refine ⟨fun _ => 0,fun _ => ⟨PosSemidef.zero,by rw [sub_zero]; exact PosSemidef.one⟩,
      Subsingleton.elim _ _,by simp⟩
  | succ n =>
    obtain ⟨A,B,C,D,E,hA,hA',hB,hB',hC,hD,hE,he,hr⟩ :=
      carry_path n x hx (t := 0) le_rfl zero_le_one
    have hB'' : Effect B := by
      have h := (head_psd _).add hB'
      refine ⟨hB,?_⟩
      convert h using 1
      abel
    have hA'' := add_first hA hA'
    have hc := (rank_add_bound (head n) A).trans (Nat.add_le_add_right (head_rank _) _)
    rw [zero_smul,add_zero] at he
    rw [zero_add] at hr
    refine ⟨![head n+A,B,C,D,E],?_,?_,?_⟩
    · intro i
      fin_cases i
      · exact hA''
      · exact hB''
      · exact hC
      · exact hD
      · exact hE
    · simpa [Fin.sum_univ_succ,add_assoc] using he
    · simp [Fin.sum_univ_succ] at hr ⊢
      omega

theorem five_effects (h : Effect A) :
    ∃ Y : Fin 5 → Square d, (∀ i, Effect (Y i)) ∧ ∑ i, Y i = 1+1+A ∧
      ∑ i, (Y i).rank = 2*d+⌈A.trace.re⌉₊ := by
  obtain ⟨U,x,he,hx⟩ := effect_spectrum h
  obtain ⟨Y,hY,hs,hr⟩ := diagonal_five x hx
  let W := fun i => (U : Square d)*Y i*(U : Square d)ᴴ
  have hw (i) : Effect (W i) := effect_rotate _ (hY i)
  have ht : ∑ i, W i = 1+1+A := by
    unfold W
    rw [← Matrix.sum_mul,← Matrix.mul_sum,hs,Matrix.mul_add,Matrix.mul_add,Matrix.mul_one,
      Matrix.add_mul,Matrix.add_mul,frame_back,he]
    rfl
  refine ⟨W,hw,ht,le_antisymm ?_ (five_lower (Complex.nonneg_iff.mp h.1.trace_nonneg).1 W hw ht)⟩
  simp only [W,rotate_rank,he,resolve_trace]
  exact hr

end BoundaryDomains.Rounding
