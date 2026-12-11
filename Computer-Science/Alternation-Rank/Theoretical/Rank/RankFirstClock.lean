import Theoretical.Machines.BitOracle.BitWriterFold
import Theoretical.Machines.BitOracle.BitDigits
import Theoretical.Rank.RankTruncationModel

namespace NPOracle.RankTruncation

open BitEmit

private def selectHit (x y : Bool × Bool) := if x.1 then x else y

def firstHit {n : Nat} (hit ans : Transcript n) (fair : Bool) : Bool :=
  ((List.ofFn (fun i => (hit i,ans i))).foldr selectHit (false,fair)).2

theorem firstHit_eq {Ω : Type} {n : Nat} (out : Ω → Bool) (miss : Ω → Prop)
    (ts : Fin n → Ω) (hit ans : Transcript n) (fair : Bool)
    (hh : ∀ i, hit i = true ↔ ¬miss (ts i))
    (ha : ∀ i, hit i = true → ans i = out (ts i)) :
    firstHit hit ans fair = first out miss (List.ofFn ts) fair := by
  unfold firstHit first
  rw [List.ofFn_eq_map,List.ofFn_eq_map]
  induction List.finRange n with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons,List.foldr_cons,selectHit]
    by_cases h : miss (ts i)
    · simp [h,hh,ih]
    · have yes := (hh i).mpr h
      simp [yes,ha i yes,h]

theorem firstHit_writer {X : Type} {s : X → List Bool} {n : X → Nat} {fair : X → Bool}
    (hn : Counts s n) (hit ans : ∀ x, Transcript (n x))
    (hh : Writes s (fun x => List.ofFn (hit x))) (ha : Writes s (fun x => List.ofFn (ans x)))
    (hf : Tests s fair) : Tests s (fun x => firstHit (hit x) (ans x) (fair x)) := by
  have h := Tests.digit (f := fun z : Rows n => hit z.1) (hh.row n)
    (fun z => z.2) (Counts.column s n)
  have a := Tests.digit (f := fun z : Rows n => ans z.1) (ha.row n)
    (fun z => z.2) (Counts.column s n)
  have run := Writes.foldRight (V := fun _ => Bool × Bool) hn
    (fun _ v => [v.1,v.2]) (fun _ _ _ => rfl) (fun _ => selectHit)
    (fun x => (false,fair x)) (fun x i => (hit x i,ans x i))
    ((Writes.fixed s [false]).append hf) (Writes.append h a)
    (fun _ _ _ _ hx hy => (Writes.branch hx.head hx hy).eq fun _ => by
      simp only [List.headD_cons,selectHit]; split <;> simp_all)
  exact (run.drop (Counts.constant _ 1)).head

end NPOracle.RankTruncation
