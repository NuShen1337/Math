import Theoretical.Machines.Core.IteratedGenerator
import Theoretical.Machines.BitOracle.BitWriterIndex
import Theoretical.Hierarchy.Toda.TodaUniform

namespace NPOracle.BitEmit

open IteratedGenerator SATQueryCertificate ThresholdEncoding TodaExistential.Timed

variable {A : Type} {s : A → List Bool} {n : A → Nat}

/-- Clip on every word, so the step machine cannot expand even on data
outside the invariant. The valid iterates never hit the clipping bound. -/
theorem Writes.iterate (hn : Counts s n) (v : A → Nat → List Bool)
    (start : Writes s (fun a => v a 0))
    (step : Writes (fun z : Rows n => v z.1 z.2.val) (fun z => v z.1 (z.2.val+1)))
    (bound : ∀ a i, i < n a → (v a (i+1)).length ≤ (v a i).length) :
    Writes s (fun a => v a (n a)) := by
  obtain ⟨G,hG⟩ := step
  have raw : Writes id G.generate := ⟨G, fun _ => rfl⟩
  obtain ⟨F,hF⟩ := raw.take (Writes.input id).length
  simp only [id_eq] at hF
  have small (w : List Bool) : (F.generate w).length ≤ w.length := by
    rw [hF,List.length_take]
    exact min_le_left _ _
  apply (hn.unary.append start).after
  refine ⟨repeatCalls F small, fun a => ?_⟩
  simp only [repeatCalls,split_unary]
  suffices ∀ i, i ≤ n a → F.generate^[i] (v a 0) = v a i from this _ le_rfl
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : G.generate (v a i) = v a (i+1) := hG ⟨a,i,hi⟩
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hi), hF, e]
    exact List.take_of_length_le (bound a i hi)

theorem Writes.splitUnary {w : A → List Bool}
    (h : Writes s (fun a => unary (n a) ++ w a)) : Counts s n ∧ Writes s w :=
  ⟨(h.map (stream indexOnes false)).eq fun _ => first_ones _ _,
   (h.map (stream BitStream.untag false)).eq fun _ => drop_index _ _⟩

/-- Carry a copy of the input and a countdown together with the changing
payload. The caller can read the index of the next row in descending order. -/
theorem Writes.countdown (hn : Counts s n) (v : A → Nat → List Bool)
    (start : Writes s (fun a => v a 0))
    (step : ∀ (u : Rows n → List Bool), Writes u (fun z => s z.1) →
      Counts u (fun z => n z.1 - (z.2.val+1)) → Writes u (fun z => v z.1 z.2.val) →
      Writes u (fun z => v z.1 (z.2.val+1)))
    (bound : ∀ a i, i < n a → (v a (i+1)).length ≤ (v a i).length) :
    Writes s (fun a => v a (n a)) := by
  let data := fun a i => unary (n a - i) ++ frame (s a) (v a i)
  have init : Writes s (fun a => data a 0) :=
    hn.unary.append (((Writes.input s).length.unary.append (Writes.input s)).append start)
  let u := fun z : Rows n => data z.1 z.2.val
  have pass : Writes u (fun z => data z.1 (z.2.val+1)) := by
    obtain ⟨remaining,pair⟩ := Writes.splitUnary (n := fun z : Rows n => n z.1 - z.2.val)
      (w := fun z => frame (s z.1) (v z.1 z.2.val)) (Writes.input u)
    obtain ⟨src,old⟩ := read_frame (s := u) (w := fun z => s z.1) (r := fun z => v z.1 z.2.val) pair
    have j : Counts u (fun z => n z.1 - (z.2.val + 1)) :=
      (remaining.sub (Counts.constant u 1)).same fun _ => Nat.sub_sub _ _ _
    exact j.unary.append ((src.length.unary.append src).append (step u src j old))
  have len : ∀ a i, i < n a → (data a (i+1)).length ≤ (data a i).length := by
    intro a i hi
    have := bound a i hi
    simp only [data,frame,List.length_append,unary_length]
    omega
  have res := Writes.iterate hn data init pass len
  have pair := (Writes.splitUnary (n := fun a => n a - n a)
    (w := fun a => frame (s a) (v a (n a))) res).2
  exact (read_frame (w := s) (r := fun a => v a (n a)) pair).2

end NPOracle.BitEmit
