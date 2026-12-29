import Theoretical.Inverse.SeriesDegrees.FiniteArrays
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Rational certificates for strict lower bounds on a nonnegative series -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

theorem lower_array (v : ℕ → ℝ) (n : ℕ) (a : ℝ)
    (h : a < ∑ i ∈ range n, v i) :
    ∃ r : ℕ → ℚ, (∀ i < n, (r i:ℝ) < v i) ∧ a < ∑ i ∈ range n, (r i:ℝ) := by
  induction n generalizing a with
  | zero => exact ⟨fun _ => 0,fun _ hi => (Nat.not_lt_zero _ hi).elim,by simpa using h⟩
  | succ n ih =>
    rw [sum_range_succ] at h
    obtain ⟨q,hq,he⟩ := exists_rat_btwn (show a - (∑ i ∈ range n, v i) < v n by linarith)
    obtain ⟨r,hr,hb⟩ := ih (a-q) (by linarith)
    let s := fun i => if i = n then q else r i
    have hs : ∀ i < n, s i = r i := fun i hi => by simp [s,hi.ne]
    refine ⟨s,fun i hi => ?_,?_⟩
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h'
      · simpa [s] using he
      · rw [hs i h']
        exact hr i h'
    · have hr' : ∑ i ∈ range n, (s i:ℝ) = ∑ i ∈ range n, (r i:ℝ) := by
        exact sum_congr rfl (fun i hi => by rw [hs i (mem_range.mp hi)])
      rw [sum_range_succ,hr',show s n = q by simp [s]]
      linarith

theorem prefix_certificates {v : ℕ → ℝ} (hp : ∀ i, 0 ≤ v i) (hs : Summable v) (q : ℚ) :
    (q:ℝ) < ∑' i, v i ↔
      ∃ w : ℕ × ℕ, (∀ j < w.1, (wordEntry w.2 j:ℝ) < v j) ∧ q < wordValue w.2 w.1 := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := (hs.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds h)).exists
    obtain ⟨r,hr,he⟩ := lower_array v n q hn
    obtain ⟨w,hw⟩ := word_exists n r
    refine ⟨(n,w),fun j hj => ?_,?_⟩
    · rw [hw j hj]
      exact hr j hj
    · rw [← Rat.cast_lt (K:=ℝ),wordValue,Rat.cast_sum]
      refine he.trans_eq (sum_congr rfl fun i hi => ?_)
      exact congrArg Rat.cast (hw i (mem_range.mp hi)).symm
  · rintro ⟨⟨n,w⟩,h,hq⟩
    rw [← Rat.cast_lt (K:=ℝ),wordValue,Rat.cast_sum] at hq
    refine hq.trans_le ((sum_le_sum fun i hi => (h i (mem_range.mp hi)).le).trans ?_)
    exact hs.sum_le_tsum _ (fun i _ => hp i)

end BoundaryDomains.Effective
