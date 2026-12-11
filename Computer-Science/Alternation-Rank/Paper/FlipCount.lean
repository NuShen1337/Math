import Paper.FlipCountModel
import Theoretical.Machines.Core.FiniteSums
import Paper.GraphFamilies
import Paper.Height
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace NPOracle

theorem rise_fall_balance {k : Nat} (w : Fin (k + 1) → Bool) :
    upCount w + bitValue (w 0) = downCount w + bitValue (w (Fin.last k)) := by
  induction k with
  | zero => simp [upCount, downCount, show (Fin.last 0) = (0 : Fin 1) from rfl]
  | succ k ih =>
    let tail (i : Fin (k + 1)) := w i.succ
    have ht := ih tail
    have hstep : rising w 0 + bitValue (w 0) =
        falling w 0 + bitValue (w (0 : Fin (k + 1)).succ) := by
      change indicator (w 0 = false ∧ w (0 : Fin (k + 1)).succ = true) 1 + bitValue (w 0) =
        indicator (w 0 = true ∧ w (0 : Fin (k + 1)).succ = false) 1 + bitValue (w (0 : Fin (k + 1)).succ)
      cases w 0 <;> cases w (0 : Fin (k + 1)).succ <;> simp [indicator, bitValue]
    unfold upCount downCount
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    change rising w 0 + upCount tail + bitValue (w 0) =
      falling w 0 + downCount tail + bitValue (tail (Fin.last k))
    change _ = _ + bitValue (tail 0) at hstep
    omega

theorem word_changes_eq_counts {k : Nat} (w : Fin (k + 1) → Bool) :
    wordChanges w = upCount w + downCount w := by
  unfold wordChanges upCount downCount
  rw [total_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hp : w i.castSucc <;> cases hq : w i.succ <;>
    simp [rising, falling, hp, hq, indicator]

theorem up_count_le_down_add_one {k : Nat} (w : Fin (k + 1) → Bool) :
    upCount w ≤ downCount w + 1 := by
  have h := rise_fall_balance w
  have hvalue : bitValue (w (Fin.last k)) ≤ 1 := by unfold bitValue; split <;> omega
  omega

variable {n k : Nat} {G : SignedDAG n}

/-- Charge a falling bit to a positive parent's fall or a negative parent's
rise on the same transition. A sum over parents can count a step multiple times. -/
theorem downflip_parent_charge (v : Fin (k + 1) → Transcript n) (hchain : TranscriptChain G v)
    (i : Fin n) :
    downCount (vertexWord v i) ≤
      ∑ j : Fin i.val,
        (indicator (G.pos i j) (downCount (vertexWord v ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) +
          indicator (G.neg i j) (upCount (vertexWord v ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩))) := by
  let parent (j : Fin i.val) : Fin n := ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
  let f (j : Fin i.val) (t : Fin k) :=
    indicator (G.pos i j) (falling (vertexWord v (parent j)) t) +
      indicator (G.neg i j) (rising (vertexWord v (parent j)) t)
  calc
    _ ≤ ∑ t, ∑ j, f j t := by
      apply Finset.sum_le_sum
      intro t _
      by_cases h : v t.castSucc i = true ∧ v t.succ i = false
      · have hc := hchain t.castSucc t.succ (Nat.lt_succ_self _)
        have hblock : BlocksComparison G i (history (v t.castSucc) i) (history (v t.succ) i) :=
          blocks_iff_not_le.mpr fun hl => Bool.noConfusion (h.2.symm.trans (hc i h.1 hl))
        obtain ⟨j, hj⟩ := hblock
        have hsum : f j t ≤ ∑ j, f j t :=
          Finset.single_le_sum (f := fun j => f j t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have hu : 1 ≤ f j t := by
          rcases hj with ⟨hs, h₁, h₂⟩ | ⟨hs, h₁, h₂⟩
          · unfold f falling
            rw [indicator_true hs, indicator_true (show
              vertexWord v (parent j) t.castSucc = true ∧ vertexWord v (parent j) t.succ = false
              from ⟨h₁, h₂⟩)]
            omega
          · unfold f rising
            rw [indicator_true hs, indicator_true (show
              vertexWord v (parent j) t.castSucc = false ∧ vertexWord v (parent j) t.succ = true
              from ⟨h₁, h₂⟩)]
            omega
        unfold falling
        rw [indicator_true h]
        exact hu.trans hsum
      · unfold falling
        rw [indicator_false h]
        exact Nat.zero_le _
    _ = ∑ j, ∑ t, f j t := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      unfold f upCount downCount
      rw [Finset.sum_add_distrib]
      by_cases hpos : G.pos i j <;> by_cases hneg : G.neg i j <;>
        simp [indicator, hpos, hneg, parent]

theorem downflip_recursive_bound (v : Fin (k + 1) → Transcript n)
    (hchain : TranscriptChain G v) (i : Fin n) :
    downCount (vertexWord v i) ≤ downBudget G i := by
  apply (downflip_parent_charge v hchain i).trans
  rw [downBudget.eq_1]
  apply Finset.sum_le_sum
  intro j _
  let p : Fin n := ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
  have hd := downflip_recursive_bound v hchain p
  have hu := up_count_le_down_add_one (vertexWord v p)
  dsimp only [p] at hd hu
  by_cases hp : G.pos i j <;> by_cases hn : G.neg i j <;>
    simp [indicator, hp, hn] <;> omega
termination_by i.val
decreasing_by exact j.isLt

theorem word_changes_le_support {g : Transcript n → Bool} (support : Finset (Fin n))
    (hs : ∀ x y, (∀ i ∈ support, x i = y i) → g x = g y)
    (v : Fin (k + 1) → Transcript n) :
    wordChanges (g ∘ v) ≤ ∑ i ∈ support, wordChanges (vertexWord v i) := by
  calc
    _ ≤ ∑ t : Fin k, ∑ i ∈ support, indicator (v t.castSucc i ≠ v t.succ i) 1 := by
      rw [wordChanges, total_eq_sum]
      apply Finset.sum_le_sum
      intro t _
      by_cases ht : g (v t.castSucc) ≠ g (v t.succ)
      · have hdiff : ∃ i ∈ support, v t.castSucc i ≠ v t.succ i := by
          by_contra hn
          push Not at hn
          exact ht (hs _ _ hn)
        obtain ⟨i, hi, hne⟩ := hdiff
        change indicator (g (v t.castSucc) ≠ g (v t.succ)) 1 ≤ _
        rw [indicator_true ht]
        simpa only [indicator_true hne] using
          Finset.single_le_sum (f := fun i => indicator (v t.castSucc i ≠ v t.succ i) 1)
            (fun _ _ => Nat.zero_le _) hi
      · change indicator (g (v t.castSucc) ≠ g (v t.succ)) 1 ≤ _
        rw [indicator_false ht]
        exact Nat.zero_le _
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [wordChanges, total_eq_sum, vertexWord]

/-- The directional rank bound summed over any support of the output. -/
theorem rank_le_directional_budget {g : Transcript n → Bool} {F : System n}
    (hF : Respects G F) (support : Finset (Fin n))
    (hs : ∀ x y, (∀ i ∈ support, x i = y i) → g x = g y)
    (hr : RankAtLeast G g F k) :
    k ≤ ∑ i ∈ support, (2 * downBudget G i + 1) := by
  obtain ⟨v, _, ha, hc, _⟩ := (rank_certificate _ _ _ hF _).mp hr
  have hf : wordChanges (g ∘ v) = k := by
    rw [wordChanges, total_eq_sum]
    simp only [Function.comp_apply, indicator_true (ha _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.mul_one]
    rfl
  rw [← hf]
  apply (word_changes_le_support support hs v).trans
  apply Finset.sum_le_sum
  intro i _
  have hd := downflip_recursive_bound v hc i
  have hu := up_count_le_down_add_one (vertexWord v i)
  rw [word_changes_eq_counts]
  omega

theorem rank_le_vertex_budget {F : System n} (hF : Respects G F) (i : Fin n)
    (hr : RankAtLeast G (fun x => x i) F k) : k ≤ 2 * downBudget G i + 1 := by
  simpa only [Finset.sum_singleton] using
    rank_le_directional_budget hF {i} (fun _ _ h => h i (Finset.mem_singleton_self i)) hr

theorem rank_le_score_span {g : Transcript n → Bool} {F : System n}
    {w : Fin n → Nat} (hw : WeightEquation G w) (hr : RankAtLeast G g F k) : k ≤ total w := by
  obtain ⟨H, v, _, ha, hchain, hrun⟩ := hr
  have hx (j : Fin (k + 1)) : j.val ≤ score w (v j) := by
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hstep : Below (H j.castSucc) (H j.succ) :=
        hchain _ _ (Nat.le_succ _)
      have hcert : Certified (H j.succ) (v j.castSucc) := by
        intro i hi hv
        exact hstep i _ ((hrun j.castSucc).2.2 i |>.mp hv)
      have hne : v j.castSucc ≠ v j.succ := fun h => ha j (congrArg g h)
      have hgap := drop_decreases hw
        ⟨hne.symm, H j.succ, (hrun j.succ).1, (hrun j.succ).2.2, hcert⟩
      change j.val ≤ score w (v j.castSucc) at ih
      change j.val + 1 ≤ score w (v j.succ)
      change score w (v j.castSucc) + _ ≤ score w (v j.succ) at hgap
      omega
  exact (hx (Fin.last k)).trans (score_le_weight w _)

end NPOracle
