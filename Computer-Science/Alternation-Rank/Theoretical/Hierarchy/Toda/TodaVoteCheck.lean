import Theoretical.Hierarchy.Toda.TodaVoteLayout
import Theoretical.Hierarchy.Toda.TodaUniform

namespace NPOracle.TodaVote

open BitEmit SATQueryCertificate RawSATBatch

def legal {m b : Nat} (a : Trial m b) :=
  !a.1 || (decide (a.2.1 = fun _ => false) && decide (a.2.2 = fun _ => false))

def check {m b : Nat} (w : List Bool) (x : Samples m b) :=
  decide (∀ i, legal (x i) = true) && decide (b+1 ≤ ∑ i, (hit (padded w) (x i)).toNat)

theorem check_iff {m b : Nat} (w : List Bool) (x : Samples m b) :
    check w x = true ↔ accept (padded w) x := by
  simp [check,accept,legal,valid]

variable {A : Type} {s w : A → List Bool} {m b : A → Nat}

theorem check_writer {x : (a : A) → Transcript ((2*b a+1)*(m a+(b a+1)+1))}
    (hw : Writes s w) (hm : Counts s m) (hb : Counts s b)
    (hx : Writes s (fun a => List.ofFn (x a))) :
    Tests s (fun a => check (w a) (unpack (m a) (b a) (x a))) := by
  let n := fun a => 2*b a+1
  let u := fun r : Rows n => unpack (m r.1) (b r.1) (x r.1) r.2
  let t := rowInput s n
  have hn : Counts s n := ((Counts.constant _ 2).mul hb).add (Counts.constant _ 1)
  have succ := hb.add (Counts.constant _ 1)
  obtain ⟨flag,data,tail⟩ := samples_bits hm hb hx
  have zero := blank (x := fun r => (u r).2.1) (hm.row n) data
  have pad := blank (x := fun r => (u r).2.2) (succ.row n) tail
  have good : Tests t (fun r => legal (u r)) := either flag.not (both zero pad)
  have test := padded_writer (x := fun r => (u r).2.1) (hw.row n) data
  have vote : Tests t (fun r => hit (padded (w r.1)) (u r)) := both (both flag.not test) pad
  have all := forall_test hn (fun a i => legal (u ⟨a,i⟩)) good
  have sum := Counts.sum hn (fun a i => (hit (padded (w a)) (u ⟨a,i⟩)).toNat) (count vote)
  exact both all (succ.le sum)

def width (m b : Nat) := b+(2*b+1)*(m+(b+1)+1)

def evaluate (G : Generator) (w : List Bool) (m b : Nat) (x : Transcript (width m b)) :=
  let parts := layout m b x
  check (G.generate (beforeInput w parts.1)) parts.2

theorem evaluate_writer (G : Generator) {x : (a : A) → Transcript (width (m a) (b a))}
    (hw : Writes s w) (hm : Counts s m) (hb : Counts s b)
    (hx : Writes s (fun a => List.ofFn (x a))) :
    Tests s (fun a => evaluate G (w a) (m a) (b a) (x a)) := by
  obtain ⟨coins,rows⟩ := separate (n := fun a => (2*b a+1)*(m a+(b a+1)+1)) (x := x) hb hx
  have query := ((hw.length.unary.append hw).append coins).map
    (show Computes G.generate from ⟨G,rfl⟩)
  exact check_writer query hm hb rows

theorem evaluate_count (G : Generator) (word : List Bool) (m b : Nat) :
    eventCount (Transcript (width m b)) (fun x => evaluate G word m b x = true) =
      votes (m := m) (b := b) (fun r => padded (G.generate (beforeInput word r))) :=
  reindex (layout m b) (fun _ => check_iff _ _)

end NPOracle.TodaVote
