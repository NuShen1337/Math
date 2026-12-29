import Statement.Inverse.Construction.Definitions
import Theoretical.Foundations.Tables.Optimality

/-! # The denominator in a rational target changes the locking threshold -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Asymptotics
open scoped Classical ENat

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
  {E : V → V → Prop} {F : Coeff} {z a b u v ε c C α β : ℝ} {d D m k p q Q : ℕ}

theorem denominator_lock {j : ℤ} (hq : 0 < q) (hd : 0 < d)
    (ht : (d:ℝ)*((q:ℝ)*ε) < 1) (P : Table V d)
    (hs : (j:ℝ)/q - ε ≤ score P) : (j:ℝ)/q ≤ score P := by
  have hd' : 0 < (d:ℝ) := by positivity
  have hq' : 0 < (q:ℝ) := by positivity
  have hl : (j:ℝ) - ε*q ≤ score P * q := by
    have h := (div_le_iff₀ hq').mp (sub_le_iff_le_add.mp hs)
    linarith
  have h := mul_le_mul_of_nonneg_right hl hd'.le
  rw [score,mul_right_comm ((totalRank P:ℝ)/d),div_mul_cancel₀ _ hd'.ne'] at h
  have hb : (j:ℝ)*d < (q:ℝ)*totalRank P + 1 := by linarith
  have hi : j*(d:ℤ) < q*(totalRank P:ℤ) + 1 := by exact_mod_cast hb
  have ha : (j:ℝ)*d ≤ (q:ℝ)*totalRank P := by exact_mod_cast Int.lt_add_one_iff.mp hi
  rw [score,div_le_div_iff₀ hq' hd',mul_comm (totalRank P:ℝ)]
  exact ha

theorem denominator_reaches {j : ℤ} (hq : 0 < q) (he : 0 ≤ ε)
    (ht : (d:ℝ)*((q:ℝ)*ε) < 1) :
    Reaches F E z ((j:ℝ)/q-ε) d ↔ Reaches F E z ((j:ℝ)/q) d := by
  constructor
  · rintro ⟨hd,P,hp,hs⟩
    exact ⟨hd,P,hp,denominator_lock hq hd ht P hs⟩
  · exact fun h => h.relax le_rfl (sub_le_self _ he)

end BoundaryDomains.Joint
