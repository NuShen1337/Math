import Theoretical.Hierarchy.Field.ResidueUniformModel
import Paper.CompleteNegative

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

theorem entry_code (n i : Nat) : coeffs (entry n i) = List.ofFn (binaryTranscript n i) := by
  rw [coeffs,entry,Equiv.apply_symm_apply]

private theorem shift (n i : Nat) :
    binaryTranscript n (2^n+i) = binaryTranscript n i := by
  apply binaryValue_injective
  rw [binaryValue_encode,binaryValue_encode,Nat.add_mod_left]

private theorem split (n i : Nat) (hi : i < 2^n) :
    entry (n+1) i = Fin.cons 0 (entry n i) ∧
    entry (n+1) (2^n+i) = Fin.cons 1 (entry n i) := by
  have hp : 2^(n+1) = 2^n * 2 := pow_succ ..
  have next : 2^n+i < 2^(n+1) := by omega
  have small : i < 2^(n+1) := by omega
  constructor
  · funext j
    induction j using Fin.cases with
    | zero =>
      change coefficientCode.symm (binaryTranscript (n+1) i 0) = _
      simp only [binaryTranscript,Fin.cases_zero,Nat.mod_eq_of_lt small,decide_eq_false hi.not_ge,
        Fin.cons_zero]
      rfl
    | succ j => rw [Fin.cons_succ]; rfl
  · funext j
    induction j using Fin.cases with
    | zero =>
      change coefficientCode.symm (binaryTranscript (n+1) (2^n+i) 0) = _
      simp only [binaryTranscript,Fin.cases_zero,Nat.mod_eq_of_lt next,
        decide_eq_true (Nat.le_add_right _ _),Fin.cons_zero]
      rfl
    | succ j =>
      rw [Fin.cons_succ]
      change coefficientCode.symm (binaryTranscript n (2^n+i) j) = _
      rw [shift]
      rfl

/-- Numeric enumeration preserves the first successful modulus,
including the relative order of candidates sharing a prefix. -/
theorem order (n : Nat) :
    coefficientVectors n = (List.range (2^n)).map (entry n) := by
  induction n with
  | zero =>
    change [Fin.elim0] = [entry 0 0]
    exact congrArg (fun f : Coefficients 0 => [f]) (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [coefficientVectors,ih,pow_succ,Nat.mul_two,List.range_add,List.map_append,
      List.map_map,List.map_map,List.map_map]
    exact congrArg₂ (· ++ ·)
      (List.map_congr_left fun i hi => (split n i (List.mem_range.mp hi)).1.symm)
      (List.map_congr_left fun i hi => (split n i (List.mem_range.mp hi)).2.symm)

end NPOracle.BinaryResidue.Uniform
