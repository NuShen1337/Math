import Theoretical.Foundations.PrimeProgram.EvaluatePrime
import Paper.Foundations.ImageOrder.GeneratedClock
import Paper.Foundations.Groups.VanishingAssignment
import Theoretical.Foundations.ImageOrder.OrbitMultiplicity

/-! # Finite images give a simultaneous operator norm bound at every prime -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p d : ℕ}

variable [Fact p.Prime]

theorem prime_clock {j : ℕ} (hj : 0 < j) :
    ∃ d, 0 < d ∧ ∃ X : BoundaryDomains.Table (PrimeKey p) d,
      Feasible .complex X ∧
      ∀ i, ‖eval X (primeList p i)‖ ≤ 10*Real.pi/(↑(p^j-1 : ℕ) : ℝ) := by
  have hp : p.Prime := Fact.out
  have hm : 0 < p^j-1 :=
    Nat.sub_pos_of_lt (lt_of_le_of_lt (show 1 ≤ j from hj) (Nat.lt_pow_self hp.one_lt))
  obtain ⟨ξ,hξ,he⟩ := small_scalar _ hm
  obtain ⟨G,_,_,F,w,hl,hw,hc,ho,_⟩ := generated_clock p j hj
  obtain ⟨d,hd,ρ,_,hu,hρ⟩ := sector_multiplicity w hc ξ (ho.symm ▸ hξ)
  let S : Fin 3 → LocalTable p →* (Sq d)ˣ := fun i => ρ.comp (F i)
  let T : PrimeEntry p d := fun i => S i
  have hlink (i : Fin 3) (x : Root p) : T i (right p x) = T (i+1) (left p x) :=
    congrArg ρ (hl i x)
  let X := primeWrite T (ρ w).val
  have hx : Feasible .complex X :=
    prime_write_feasible (fun _ _ => hu _) (hu w)
  have ht : primeRead hx = T := prime_read_write (fun i => map_one (S i)) hlink hx
  have hv : primePhase T = (ρ w).val := by
    change (readWord (fun i x => ρ (F i (left p x))) (mainWord p)).val = _
    rw [word_of_hom,hw]
  refine ⟨d,NeZero.pos d,X,hx,?_⟩
  have hb : (0:ℝ) ≤ 10*Real.pi/(↑(p^j-1 : ℕ) : ℝ) := by positivity
  rintro (⟨k,i,g,l⟩|m|_)
  · rw [prime_multiplication hx,ht]
    have hmul : (T i (g*l)).val = (T i g).val * (T i l).val :=
      congrArg Units.val (map_mul (S i) g l)
    rwa [hmul,sub_self,norm_zero]
  · rw [prime_word_test hx,ht,hv]
    change ‖(ρ w).val - (ρ w).val‖ ≤ _
    rwa [sub_self,norm_zero]
  · rw [prime_quartic_test]
    change ‖quartic (ρ w).val‖ ≤ _
    rwa [hρ,scalar_residual]

theorem prime_small (p : ℕ) [Fact p.Prime] {t : ℝ} (ht : 0 < t) :
    ∃ d, 0 < d ∧ ∃ X : BoundaryDomains.Table (PrimeKey p) d,
      Feasible .complex X ∧ ∀ i, ‖eval X (primeList p i)‖ ≤ t := by
  have hp : p.Prime := Fact.out
  obtain ⟨n,hn⟩ := exists_nat_gt (10*Real.pi/t)
  obtain ⟨d,hd,X,hx,hu⟩ := prime_clock (p:=p) (Nat.succ_pos n)
  have hm : n ≤ p^(n+1)-1 := by
    have := Nat.lt_pow_self (n:=n+1) hp.one_lt
    omega
  have hb : 10*Real.pi/t < (↑(p^(n+1)-1 : ℕ) : ℝ) :=
    hn.trans_le (by exact_mod_cast hm)
  have hh : (0:ℝ)<(↑(p^(n+1)-1 : ℕ) : ℝ) := lt_trans (by positivity) hb
  refine ⟨d,hd,X,hx,fun i => (hu i).trans (le_of_lt ?_)⟩
  rw [div_lt_iff₀ hh,mul_comm t]
  exact (div_lt_iff₀ ht).mp hb

end BoundaryDomains.RootTable
