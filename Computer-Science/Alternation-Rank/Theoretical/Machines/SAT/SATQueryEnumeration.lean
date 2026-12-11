import Theoretical.Machines.SAT.SATQueryCertificate

namespace NPOracle.SATQueryCertificate

open Turing ThresholdEncoding

def assignments (q : Query) : List (Transcript q.width) :=
  (List.finRange (2^q.width)).map fun i => binaryTranscript q.width i.val

def decideWord (word : List Bool) : Bool :=
  match read word with
  | none => false
  | some q => (assignments q).any q.formula.eval

theorem all_assignments (q : Query) (x : Transcript q.width) : x ∈ assignments q := by
  let i : Fin (2^q.width) := ⟨binaryValue x,binary_bound x⟩
  have hx : binaryTranscript q.width i.val = x := by
    apply binaryValue_injective
    rw [binaryValue_encode, Nat.mod_eq_of_lt (binary_bound x)]
  exact List.mem_map.mpr ⟨i,List.mem_finRange i,hx⟩

theorem decides_sat (word : List Bool) : decideWord word = true ↔ CircuitSATGeneratorTM.SAT word := by
  rw [sat_iff_read]
  cases h : read word with
  | none => simp [decideWord,h]
  | some q =>
    simp only [decideWord,h,List.any_eq_true,Option.some.injEq]
    constructor
    · rintro ⟨x,_,sat⟩
      exact ⟨q,rfl,x,sat⟩
    · rintro ⟨r,rfl,x,sat⟩
      exact ⟨x,all_assignments q x,sat⟩

theorem assignment_count (q : Query) : (assignments q).length = 2^q.width := by
  simp [assignments]

/-- The enumeration uses at most this many calls to the assignment checker.
The bound counts calls for the decoded query, with no calls on failed parses. -/
def enumerationCalls (word : List Bool) : Nat :=
  ((read word).map fun q => (assignments q).length).getD 0

theorem enumerationCalls_le (word : List Bool) : enumerationCalls word ≤ 2^word.length := by
  cases h : read word with
  | none => simp [enumerationCalls,h]
  | some q =>
    have width : q.width ≤ word.length := by
      rw [read_exact h]
      simp [encode]
      omega
    simpa only [enumerationCalls,h,Option.map_some,Option.getD_some,assignment_count] using
      Nat.pow_le_pow_right (by decide : 0 < 2) width

/-- The sum of budgets reserved for all checker calls on a generated query
is exponential in the polynomial bound on the query's raw length. -/
theorem generated_enumeration_budget (G : Generator) (program history : List Bool) :
    let L := G.queryClock.eval (frame program history).length
    let word := G.query program history
    enumerationCalls word * checkClock word.length ≤ 2^L * checkClock L := by
  have queryLen := generated_query_length G program history
  refine Nat.mul_le_mul ((enumerationCalls_le (G.query program history)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) queryLen)) ?_
  unfold checkClock
  gcongr

end NPOracle.SATQueryCertificate
