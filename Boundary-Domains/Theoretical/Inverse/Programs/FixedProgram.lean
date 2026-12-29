import Theoretical.Inverse.Programs.ProgramPrice
import Theoretical.Inverse.Programs.WindowRank

/-! # Exact local constancy of the complex threshold price -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {V J : Type*} {d : ℕ} {F : Coeff} {L : J → Expr V}
  {t s : ℝ} {X : Table V d}
variable [Fintype J] [Fintype V]

theorem fixed_plateau (L : J → Expr V) (d : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t, 0 ≤ t → t ≤ r → price .complex L d t = price .complex L d 0 := by
  obtain ⟨u,_,hp,hu⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose A ha he using fun n => price_attained .complex L d (u n)
  obtain ⟨X,hx,φ,hφ,h⟩ := compact_tuple ha
  obtain ⟨n,hn⟩ := (moving_numerator (L := L) h (hu.comp hφ.tendsto_atTop)
    (fun i => (hp (φ i)).le)).exists
  refine ⟨u (φ n),hp _,fun t ht hle => le_antisymm (price_antitone _ _ _ le_rfl ht) ?_⟩
  calc
    _ ≤ (numerator L 0 X : ℝ)/d := price_le _ _ hx
    _ ≤ (numerator L (u (φ n)) (A (φ n)) : ℝ)/d :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg d)
    _ = _ := he (φ n)
    _ ≤ _ := price_antitone _ _ _ ht hle

theorem fixed_limit (L : J → Expr V) (d : ℕ) :
    Tendsto (price .complex L d) (𝓝[>] 0) (𝓝 (price .complex L d 0)) := by
  obtain ⟨r,hr,h⟩ := fixed_plateau L d
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t ht hu
  exact (h t (le_of_lt ht) (le_of_lt hu)).symm

end BoundaryDomains.Program
