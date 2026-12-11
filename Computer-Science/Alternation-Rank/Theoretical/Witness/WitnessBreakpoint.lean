import Theoretical.Witness.WitnessBreakpointQuery
import Paper.Activation
import Theoretical.Machines.Core.ThresholdEncoding
import Theoretical.Machines.BitOracle.BitChecks
import Paper.NegativeSharp

namespace NPOracle.WitnessBreakpoint

open OracleDiagonal AdaptiveSATBlocks ThresholdEncoding BitEmit ProjectionBucket

variable {q b cut : Nat}

theorem branch_spec (O : Oracle) (x : Transcript q) (z : Transcript (q*b)) :
    (∀ t ∈ branch x z, O t.1 = t.2) ↔ ∀ i, x i = true → O (request x z i) = true := by
  simp [branch]

theorem truth (O : Oracle) (q b cut : Nat) :
    (query q b cut).truth O ↔ cut ≤ binaryValue (run (system O q b)) := by
  constructor
  · rintro ⟨_,⟨x,z,h,rfl⟩,yes⟩
    have cert : Certified (system O q b) x :=
      fun i _ hi => ⟨readTable z i,(branch_spec O x z).mp yes i hi⟩
    by_cases e : x = run (system O q b)
    · exact e ▸ h
    · exact h.trans (certified_binary_lt (run_spec _) cert e).le
  · intro h
    let x := run (system O q b)
    have wit (i : Fin q) : ∃ y : Transcript b, x i = true → O (address i (history x i) y) = true := by
      by_cases hi : x i = true
      · obtain ⟨y,hy⟩ := (run_spec (system O q b) i).mp hi
        exact ⟨y, fun _ => hy⟩
      · exact ⟨fun _ => false,fun e => (hi e).elim⟩
    choose y hy using wit
    let z : Transcript (q*b) := fun t => y (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
    refine ⟨branch x z,⟨x,z,h,rfl⟩,(branch_spec O x z).mpr ?_⟩
    intro i hi
    have e : readTable z i = y i := by funext j; simp only [z,AdaptiveSATBlocks.readTable,Equiv.symm_apply_apply]
    simpa only [request,e] using hy i hi

theorem certificate (O : Oracle) (q b cut : Nat) :
    cut ≤ binaryValue (run (system O q b)) ↔
    ∃ (x : Transcript q) (z : Transcript (q*b)), accepts cut x (fun i => O (request x z i)) := by
  rw [← truth]
  constructor
  · rintro ⟨_,⟨x,z,h,rfl⟩,yes⟩
    exact ⟨x,z,h,(branch_spec O x z).mp yes⟩
  · rintro ⟨x,z,h,yes⟩
    exact ⟨branch x z,⟨x,z,h,rfl⟩,(branch_spec O x z).mpr yes⟩

variable {A : Type} {s : A → Word} {m n : A → Nat}

/-- One address per row. Only rows with positive candidate bits need a test. -/
theorem requests (hm : Counts s m) (hn : Counts s n)
    (x : ∀ a, Transcript (m a)) (z : ∀ a, Transcript (m a*n a))
    (hx : Writes s (fun a => List.ofFn (x a))) (hz : Writes s (fun a => List.ofFn (z a))) :
    Writes (rowInput s m) (fun a => request (x a.1) (z a.1) a.2) := by
  have i := Counts.column s m
  have hist := Writes.history (v := fun a : Rows m => x a.1) (hx.row m) (fun a => a.2) i
  have mark := Writes.subrow (m := fun a : Rows m => m a.1) (hn.row m)
    (bits := fun a => z a.1) (hz.row m) (fun a => a.2) i
  exact ((((hm.row m).unary.append i.unary).append hist).append mark)

private theorem digits (x : ∀ a, Transcript (m a)) (hx : Writes s (fun a => List.ofFn (x a))) :
    Writes s (fun a => lowBits (m a) (binaryValue (x a))) := by
  refine (hx.map BitEmit.reverse).eq fun a => ?_
  rw [← NegativeSharp.bits,encode_binaryValue]

theorem verifier (hm : Counts s m) (cut x answers : ∀ a, Transcript (m a))
    (hc : Writes s (fun a => List.ofFn (cut a))) (hx : Writes s (fun a => List.ofFn (x a)))
    (ha : Writes s (fun a => List.ofFn (answers a))) :
    Checks s (fun a => accepts (binaryValue (cut a)) (x a) (answers a)) := by
  have cmp := lowBits_le (digits cut hc) (digits x hx) (fun _ => binary_bound _) (fun _ => binary_bound _)
  have col := Counts.column s m
  have yes := Tests.digit (f := fun a : Rows m => x a.1) (hx.row m) (fun a => a.2) col
  have ans := Tests.digit (f := fun a : Rows m => answers a.1) (ha.row m) (fun a => a.2) col
  exact (cmp.check fun _ => decide_eq_true_iff).and
    (Checks.all hm (fun a i => x a i = true → answers a i = true) (yes.isTrue.imp ans.isTrue))

end NPOracle.WitnessBreakpoint
