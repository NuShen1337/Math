import Theoretical.Hierarchy.Advice.UniformLowerFormula
import Theoretical.Hierarchy.Advice.BoundedFanInCompiler

namespace NPOracle.LocalArithmetization.UniformLower

open BoundedFanInCompiler BitEmit ThresholdEncoding SATQueryCertificate TodaExistential.Timed

variable {n : Nat}

def capacity (inputs gates bound : Nat) :=
  let maxG := 3 * (gates * bound)
  let maxW := inputs + maxG
  2*((inputs + gates)*(2*maxW+1)) + 1 + (maxG+1 + maxG*(2*(3*maxW+9)+1))

private theorem node_bound (C : BooleanCircuit n) (l : Nat)
    (h : ∀ i, (C.gate i).size ≤ l) : C.formulaNodes ≤ C.gateCount*l := by
  have le (xs : List (Fin C.gateCount)) : (xs.map fun i => (C.gate i).size).sum ≤ xs.length*l := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have := h i
      omega
  simpa only [List.length_finRange,BooleanCircuit.formulaNodes] using le (List.finRange C.gateCount)

private theorem prefix_le (C : BooleanCircuit n) (i j : Nat) (hi : i ≤ j) (hj : j ≤ C.gateCount) :
    (lowerPrefix C i (hi.trans hj)).built.count ≤ (lowerPrefix C j hj).built.count := by
  induction j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hi; exact le_rfl
  | succ j ih =>
    rcases hi.eq_or_lt with rfl | lt
    · exact le_rfl
    · have hi' : i ≤ j := Nat.le_of_lt_succ lt
      refine (ih hi' (Nat.le_of_succ_le hj)).trans ?_
      let prev := lowerPrefix C j (Nat.le_of_succ_le hj)
      conv_rhs => rw [lowerPrefix]
      exact (emitFormula prev.built prev.wire (C.gate ⟨j,hj⟩).lower).count_le

theorem prefix_length (C : BooleanCircuit n) (l : Nat) (h : ∀ i, (C.gate i).size ≤ l)
    (i : Nat) (hi : i ≤ C.gateCount) :
    (prefixCode (lowerPrefix C i hi)).length ≤ capacity n C.gateCount l := by
  let p := lowerPrefix C i hi
  let maxG := 3*(C.gateCount*l)
  have gates : p.built.count ≤ maxG :=
    (prefix_le C i C.gateCount hi le_rfl).trans ((lower_circuit_gate_count C).trans
      (Nat.mul_le_mul_left 3 (node_bound C l h)))
  have henv : (env p.wire).length ≤ (n + C.gateCount)*(2*(n+maxG)+1) :=
    (env_length p.wire).trans (Nat.mul_le_mul (by omega) (by omega))
  have hstore : (store p.built).length ≤ maxG+1 + maxG*(2*(3*(n+maxG)+9)+1) :=
    (store_length p.built).trans (Nat.add_le_add (by omega) (Nat.mul_le_mul gates (by omega)))
  change (frame (env p.wire) (store p.built)).length ≤
    2*((n + C.gateCount)*(2*(n+maxG)+1))+1 + (maxG+1 + maxG*(2*(3*(n+maxG)+9)+1))
  rw [frame,List.length_append,List.length_append,unary_length]
  omega

variable {A : Type} {s : A → List Bool} {m k : A → Nat}

theorem capacity_writer (hm : Counts s m) (hk : Counts s k) (l : Nat) :
    Counts s (fun a => capacity (m a) (k a) l) := by
  let c := Counts.constant s
  have g := (c 3).mul (hk.mul (c l))
  have w := hm.add g
  exact (((c 2).mul ((hm.add hk).mul (((c 2).mul w).add (c 1)))).add (c 1)).add
    ((g.add (c 1)).add (g.mul (((c 2).mul (((c 3).mul w).add (c 9))).add (c 1))))

theorem init_writer (hm : Counts s m) (C : ∀ a, BooleanCircuit (m a)) :
    Writes s (fun a => prefixCode (lowerPrefix (C a) 0 (Nat.zero_le _))) := by
  have body := Writes.rows hm (fun _ i => frame (List.replicate i.val true) [])
    (Writes.pair (Counts.column s m) (Writes.fixed _ []))
  have ren : Writes s (fun a => env (fun i : Fin (m a + 0) => i)) :=
    body.eq fun a => by rw [env,table,List.ofFn_eq_map,List.flatMap_map]; rfl
  exact ren.pair (Writes.fixed _ [false])

theorem advance_writer (hm : Counts s m) (C : ∀ a, BooleanCircuit (m a)) (l : Nat)
    (small : ∀ a i, ((C a).gate i).size ≤ l) (i : ∀ a, Fin (C a).gateCount)
    (old : Writes s (fun a => prefixCode (lowerPrefix (C a) (i a).val (i a).isLt.le)))
    (input : Writes s (fun a => encodeFormula ((C a).gate (i a)))) :
    Writes s (fun a => prefixCode (lowerPrefix (C a) ((i a).val+1) (i a).isLt)) := by
  let p := fun a => lowerPrefix (C a) (i a).val (i a).isLt.le
  obtain ⟨hw,hs⟩ := read_frame (s := s) (w := fun a => env (p a).wire)
    (r := fun a => store (p a).built) old
  have run := compiles l (tail := fun _ => []) hm hs hw (fun a => (C a).gate (i a))
    (fun a => small a (i a)) (input.eq fun _ => (List.append_nil _).symm)
  obtain ⟨_,result,store'⟩ := unpack run
  refine ((hw.append (Writes.pair result (Writes.fixed _ []))).pair store').eq fun a => ?_
  conv_rhs => rw [lowerPrefix,prefixCode]
  dsimp only
  rw [extend_env]
  rfl

end NPOracle.LocalArithmetization.UniformLower
