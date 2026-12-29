import Theoretical.Inverse.GamesInput.MarkedSlots
import Theoretical.Inverse.GamesInput.SumCostRate
import Paper.Inverse.SoftRegisters.JointReward

/-! # Soundness of the reward on arbitrary finite-order inputs -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment
variable {q m l i j : ℕ} {G : Game n q} {f : ℕ → Mark} {T : ℕ → ℕ}
  {P Z W : Square d} {g : Core → Square d} {y : ℝ} {b : Bool} {L : ℕ → Contest} {u' : ℕ → Bool}

theorem GamePrint.finite (h : GamePrint f T L) (hc : ∀ i, (L i).Decides (u' i))
    (hd : 0<d) (ht : D.tr=matrixTr d) (S : Subring (Square d)) :
    Reads D S (convert false f) T (payments L u') := by
  intro i g hg y hy hs
  have he := marked_cost hy ((h.words i).testing hs)
  have hz := (Unitary.mem_iff.mp (hg.units false)).1
  have hm := soft_bound (G:=(L i).game) ht (u' i)
    (fun e => Game.scaled ((hc i).sound e) hd ht) (L i).nonempty hz hg.proj
    (probe_cells hg.proj (g keyZ) (sensor_star (g keyV)) (L i).labels)
    ((L i).game.cert (g keyP) (g keyZ) (g keyV))
  have hl : (L i).labels ≤ T i+1 :=
    (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)).trans (h.slots i)
  rw [earned_choice,D.rank_proj hg.proj]
  exact hm.trans (add_le_add_right ((mul_le_mul_of_nonneg_left he (by norm_num :
    (0:ℝ) ≤ 4)).trans (game_charge hl (h.slots i) (h.questions i) hy)) _)

theorem payments_unit (L : ℕ → Contest) (b : ℕ → Bool) : UnitStream (payments L b) := by
  intro i
  have hn : 0 < (L i).slots := (L i).game.len_pos (L i).nonempty
  unfold payments Contest.reward
  split
  · exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hn)⟩
  · exact ⟨le_rfl,zero_le_one⟩

end BoundaryDomains.Controller
