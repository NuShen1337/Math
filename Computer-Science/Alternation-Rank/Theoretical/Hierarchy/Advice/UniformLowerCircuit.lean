import Theoretical.Hierarchy.Advice.UniformLowerPrefix

namespace NPOracle.LocalArithmetization.UniformLower

open BoundedFanInCompiler BitEmit ThresholdEncoding SATQueryCertificate TodaExistential.Timed

variable {A : Type} {s : A → List Bool} {n : A → Nat}

theorem run (hn : Counts s n) (C : ∀ a, BooleanCircuit (n a))
    (hg : Counts s (fun a => (C a).gateCount)) (l : Nat) (small : ∀ a i, ((C a).gate i).size ≤ l)
    (gates : Writes (rowInput s (fun a => (C a).gateCount)) (fun z => encodeFormula ((C z.1).gate z.2))) :
    Writes s (fun a => prefixCode (lowerPrefix (C a) (C a).gateCount le_rfl)) := by
  let k := fun a => (C a).gateCount
  let v := fun a i => if h : i ≤ k a then prefixCode (lowerPrefix (C a) i h) else []
  have ok (a i) (h : i ≤ k a) : v a i = prefixCode (lowerPrefix (C a) i h) := dite_eq_left h
  have init := (init_writer hn C).eq (g := fun a => v a 0) fun a => (ok a _ (Nat.zero_le _)).symm
  have len := fun a i (hi : i ≤ k a) => (congrArg List.length (ok a i hi)).le.trans
    (prefix_length (C a) l (small a) i hi)
  suffices Writes s (fun a => v a (k a)) from this.eq fun a => ok a _ le_rfl
  refine Writes.boundedSteps hg (capacity_writer hn hg l) v init ?_ len
  intro u src index old
  have inp := (index.unary.append src).after gates
  have next := advance_writer (hn.pull Sigma.fst src) (fun z => C z.1) l (fun z => small z.1)
    (fun z => z.2) (old.eq fun z => ok _ _ z.2.isLt.le) inp
  exact next.eq fun z => (ok _ _ z.2.isLt).symm

def gateRecords {n : Nat} (C : GateCircuit n) :=
  List.ofFn (fun i => encodeGate (n+i.val) (C.gate i)) ++ [encodeGate C.output.val (Gate.literal (n := 0) true)]

theorem records (hn : Counts s n) (C : ∀ a, BooleanCircuit (n a))
    (hg : Counts s (fun a => (C a).gateCount)) (l : Nat) (small : ∀ a i, ((C a).gate i).size ≤ l)
    (gates : Writes (rowInput s (fun a => (C a).gateCount)) (fun z => encodeFormula ((C z.1).gate z.2)))
    (output : Counts s (fun a => (C a).output.val)) :
    Counts s (fun a => (lowerCircuit (C a)).gateCount) ∧
    Writes s (fun a => table (gateRecords (lowerCircuit (C a)))) := by
  let p := fun a => lowerPrefix (C a) (C a).gateCount le_rfl
  obtain ⟨hw,hs⟩ := read_frame (s := s) (w := fun a => env (p a).wire)
    (r := fun a => store (p a).built) (run hn C hg l small gates)
  obtain ⟨count,old⟩ := unpack_store hs
  have out := Writes.lookupFn (xs := fun a j => List.replicate ((p a).wire j).val true) hw
    (fun a => (C a).output) output
  have pin := record_writer (Counts.constant s 1) (Counts.constant s 0) (Counts.constant s 0) out
  refine ⟨count,(old.append (pin.pair (Writes.fixed s []))).eq fun a => ?_⟩
  simp only [gateRecords,table,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

end NPOracle.LocalArithmetization.UniformLower
