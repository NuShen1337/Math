import Theoretical.Hierarchy.Advice.CountDigitOutput
import Theoretical.Machines.BitOracle.BitOracleTag
import Theoretical.Machines.BitOracle.BitOracleRepeatStep

namespace NPOracle.CountDigit

open Turing StateTransition BitOracleTime BitOracleReplay BitQuerySubstitution BitOracleCount
  ThresholdEncoding
open BitOracleReplace (Segment)
open BitOracleRepeat (growth work_size)

variable (M : Machine) (O : List Bool → Bool)

theorem select_run {s xs : List Bool} {p : Nat} (i : Nat) (h : Returns M O s xs p) :
    Returns (machine M) O (unary i ++ s) [(decode xs).testBit i]
      (i+1+p+(xs.length+1+(i+1))) := by
  obtain ⟨c,ran,halt,out⟩ := h
  have run := map_timed_run (image M i) (core M O i) ran
  obtain ⟨d,after,done,bit⟩ := exit M O c halt i xs out
  exact ⟨d,Segment.join (Segment.join (enter M O s i) run) after,done,(List.map_id _).trans bit⟩

private def gate (u v : Bool) := some (u && v)
private def merge (u v : Bool) := some (u || v)

/-- For short instances the lookup answer is carried in the first
bit. A second bit disables the result from the dummy computation. -/
noncomputable def dispatch :=
  BitOracleTag.machine (BitOracleTag.machine (machine M) gate) merge

def packet (i : Nat) (s : List Bool) (use fallback : Bool) :=
  fallback :: use :: (unary i ++ s)

theorem dispatch_run {s xs : List Bool} {p : Nat} (i : Nat) (use fallback : Bool)
    (h : Returns M O s xs p) :
    Returns (dispatch M) O (packet i s use fallback)
      [fallback || (use && (decode xs).testBit i)]
      (2*i + p + s.length + p*growth M + 7) := by
  have bound : xs.length ≤ s.length + p*growth M := by
    obtain ⟨c,run,_,eq⟩ := h
    rw [← eq,List.length_map]
    refine (work_size M O run _).trans (Nat.add_le_add_right ?_ _)
    by_cases e : M.base.k₁ = M.base.k₀
    · unfold initial
      rw [e,BitMachineCompose.init_at,List.length_map]
    · simp [initial,BitMachineCompose.init_else _ _ e]
  have a := select_run M O i h
  have b := BitOracleTag.run _ gate use O a
  have c := BitOracleTag.run _ merge fallback O (r := use && (decode xs).testBit i) b
  exact c.weaken (by omega)

end NPOracle.CountDigit
