import Theoretical.Hierarchy.Toda.TodaVoteWriter
import Theoretical.Hierarchy.Advice.RawParityWitness

namespace NPOracle.TodaVote

open BitEmit BinaryResidue TodaExistential.Timed

def padded {m : Nat} (w : List Bool) (x : Transcript m) : Bool :=
  rawParityWitness w (RawPorts.fit w.length (List.ofFn x)) &&
    ((List.ofFn x).drop w.length).all (!·)

theorem padded_count {m : Nat} (w : List Bool) (hw : w.length ≤ m) :
    eventCount (Transcript m) (fun x => padded w x = true) = rawParityWitnessCount w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hw
  let e := split w.length k
  let P := fun x => rawParityWitness w x = true
  let Q := fun y : Transcript k => y = fun _ => false
  have h : eventCount (Transcript w.length × Transcript k) (fun a => P a.1 ∧ Q a.2) =
      rawParityWitnessCount w := by rw [pair,show eventCount _ Q = 1 from single _,Nat.mul_one]; rfl
  refine Eq.trans (reindex e ?_) h
  intro x
  have fit : RawPorts.fit w.length (List.ofFn x) = (e x).1 := by
    funext i
    simp [RawPorts.fit,i.isLt.trans_le (Nat.le_add_right w.length k),e,split]
    rfl
  rw [padded,fit,split_list x,List.drop_left' List.length_ofFn,Bool.and_eq_true]
  refine and_congr Iff.rfl ?_
  rw [List.all_eq_true]
  change (∀ b ∈ List.ofFn (e x).2, (!b) = true) ↔ (e x).2 = fun _ => false
  constructor
  · intro h
    funext i
    simpa using h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    rw [h]
    rfl

theorem padded_writer {A : Type} {m : A → Nat} {s w : A → List Bool}
    {x : (a : A) → Transcript (m a)}
    (hw : Writes s w) (hx : Writes s (fun a => List.ofFn (x a))) :
    Tests s (fun a => padded (w a) (x a)) :=
  both (RawPorts.check (x := fun a => RawPorts.fit (w a).length (List.ofFn (x a)))
    hw (RawPorts.fit_writer hx hw.length)) (blank_list (hx.drop hw.length))

end NPOracle.TodaVote
