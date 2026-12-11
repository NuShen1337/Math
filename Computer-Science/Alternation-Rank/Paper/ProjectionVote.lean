import Paper.ProjectionSizes
import Theoretical.Machines.BitOracle.BitBlockRows
import Mathlib.Order.Interval.Finset.Fin

namespace NPOracle.ProjectionBucket

open BitEmit AdaptiveSATBlocks Complexity Complexity.ApproximateCounting

def votes {n e : Nat} (ans : Transcript ((n+4)*(12*e+1))) : Weak.Level n → Bool :=
  fun i => if i.val = 0 then readTable ans i 0 else majority (readTable ans i)

/-- Zero denotes an empty set. Positive codes store the exponent plus one. -/
def levelCode {n : Nat} (r : Weak.Level n → Bool) : Nat :=
  if r (Weak.zeroLevel n) then (Weak.selectedLevel r).val + 1 else 0

theorem code_lt {n : Nat} (a b : Weak.Level n → Bool) :
    levelCode a < levelCode b ↔ Weak.estimate a < Weak.estimate b := by
  unfold levelCode Weak.estimate
  by_cases ha : a (Weak.zeroLevel n) = true <;> by_cases hb : b (Weak.zeroLevel n) = true <;>
    simp [ha,hb,Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)]

private def above {n : Nat} (r : Weak.Level n → Bool) (i : Weak.Level n) :=
  decide (∃ j, (decide (i.val ≤ j.val) && r j) = true)

private theorem code_sum {n : Nat} (r : Weak.Level n → Bool) :
    levelCode r = if r (Weak.zeroLevel n) then
      ∑ i, if above r i then 1 else 0 else 0 := by
  unfold levelCode
  split
  · rename_i hz
    have h : (Weak.trueLevels r).Nonempty := ⟨Weak.zeroLevel n, by simp [Weak.trueLevels,hz]⟩
    have iff (i : Weak.Level n) : above r i = true ↔ i ≤ (Weak.trueLevels r).max' h := by
      simp only [above,decide_eq_true_eq,Bool.and_eq_true]
      constructor
      · rintro ⟨j,le,hj⟩
        exact le_trans (show i ≤ j from le) (Finset.le_max' _ j (by simp [Weak.trueLevels,hj]))
      · intro le
        exact ⟨_,le,(Finset.mem_filter.mp (Finset.max'_mem _ h)).2⟩
    simp only [Weak.selectedLevel,dite_eq_left h,iff,← Finset.sum_filter]
    have eq : Finset.univ.filter (fun i => i ≤ (Weak.trueLevels r).max' h) =
        Finset.Iic ((Weak.trueLevels r).max' h) := by ext; simp
    rw [eq]
    simp
  · rfl

variable {X : Type} {s : X → List Bool} {n e : X → Nat}

theorem votes_clock (hn : Counts s n) (he : Counts s e)
    (a : ∀ x, Transcript ((n x+4)*(12*e x+1)))
    (ha : Writes s (fun x => List.ofFn (a x))) :
    Writes s (fun x => List.ofFn (votes (a x))) := by
  let m := fun x => n x + 4
  let k := fun z : Rows m => 12 * e z.1 + 1
  have hk : Counts (rowInput s m) k := (repeats_clock he).row m
  have col := Counts.column s m
  have row := Writes.subrow (bits := fun z : Rows m => a z.1) hk
    (ha.row m) (fun z => z.2) col
  let f := fun z : Rows m => readTable (a z.1) z.2
  have bit := Tests.digit (f := fun u : Rows k => f u.1) (row.row k)
    (fun u => u.2) (Counts.column _ k)
  have pop : Counts (rowInput s m) (fun z => popCount (f z)) := by
    refine (hk.filter f bit).same fun z => ?_
    rw [← Finset.sum_filter]
    simp [popCount,k]
  have zero := Tests.digit (f := f) row (fun _ => 0) (Counts.constant _ 0)
  have maj := hk.lt ((Counts.constant _ 2).mul pop)
  apply Writes.digits (hn.add (Counts.constant _ 4))
  refine ((col.equal (Counts.constant _ 0)).cond zero maj).same fun z => ?_
  simp [votes,majority,f,k]

theorem code_clock (hn : Counts s n) (r : ∀ x, Weak.Level (n x) → Bool)
    (hr : Writes s (fun x => List.ofFn (r x))) :
    Counts s (fun x => levelCode (r x)) := by
  let m := fun x => n x + 4
  let k := fun z : Rows m => m z.1
  have hm : Counts s m := hn.add (Counts.constant _ 4)
  have zero := Tests.digit (f := r) hr (fun x => Weak.zeroLevel (n x)) (Counts.constant _ 0)
  have test := ((Counts.column s m).row k).le (Counts.column _ k)
  have bit := Tests.digit (f := fun z : Rows k => r z.1.1) ((hr.row m).row k)
    (fun z => z.2) (Counts.column _ k)
  have existsBit := Tests.some (hm.row m)
    (fun z j => decide (z.2.val ≤ j.val) && r z.1 j) (test.and bit)
  exact (zero.weight (hm.filter (fun x => above (r x)) existsBit)).same fun x =>
    (code_sum (r x)).symm

theorem vote_compare (hn : Counts s n) (he : Counts s e)
    (a b : ∀ x, Transcript ((n x+4)*(12*e x+1)))
    (ha : Writes s (fun x => List.ofFn (a x))) (hb : Writes s (fun x => List.ofFn (b x))) :
    Tests s (fun x => decide (Weak.estimate (votes (a x)) < Weak.estimate (votes (b x)))) := by
  have left := code_clock hn _ (votes_clock hn he a ha)
  have right := code_clock hn _ (votes_clock hn he b hb)
  exact (left.lt right).same fun x => by simp [code_lt]

end NPOracle.ProjectionBucket
