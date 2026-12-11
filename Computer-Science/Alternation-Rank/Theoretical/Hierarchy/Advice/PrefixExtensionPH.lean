import Theoretical.Hierarchy.Advice.PrefixExtensionWriter
import Theoretical.Hierarchy.Toda.TodaSecondLevel

namespace NPOracle

open BitEmit BitOracleTime BitQuerySubstitution TodaExistential.Timed SATQueryCertificate
  RawSATBatch Polynomial

namespace PrefixSearch.Extension

variable {R : Task} {L : List Bool → Prop}

theorem verdict_present {w c : List Bool} (len : c.length = R.width w) :
    (verdict R w c).toList.head?.isSome = R.check w c := by
  cases c with
  | nil => simp [Task.width] at len
  | cons a c => cases e : R.check w (a::c) <;> simp [verdict,e]

theorem test_pnp (hv : Verifiable R) (b : Bool) : InPNP (test R b) := by
  obtain ⟨M,time,run⟩ := hv
  have prep := writer R b (Writes.input (id : List Bool → List Bool))
  have len (u : List Bool) : (id u).length = (X : Polynomial Nat).eval u.length := by simp
  have check (u : List Bool) :
      Returns (observe M Option.isSome) answerBit
        (frame (frame (pair R b u).1 (pair R b u).2) []) [characteristic (test R b) u]
        ((time + 1).eval u.length) := by
    obtain ⟨ok,le⟩ := pair_valid R b u
    have hr := (run _ _ ok).observe Option.isSome
    have eq : characteristic (test R b) u = R.check (pair R b u).1 (pair R b u).2 :=
      Bool.eq_iff_iff.mpr (@decide_eq_true_iff (test R b u) (Classical.propDecidable _))
    rw [verdict_present ok] at hr
    rw [eq,eval_add,eval_one]
    exact hr.weaken (Nat.add_le_add_right (nat_polynomial_eval_monotone time le) _)
  obtain ⟨B,clock,h⟩ := prep.thenOracle (n := List.length)
    (z := fun u => [characteristic (test R b) u]) _ _ len check
  exact ⟨_,sat_in_np,B,clock,h⟩

/-- An extension request needs at most its own length in guessed
bits. The projection includes all malformed input words. -/
theorem extension_sigma (hd : R.Defines L) (hv : Verifiable R) : InSigmaTwo R.extendible := by
  let F (q : List Bool) (n : Nat) := ∃ t : Transcript n,
    test R (characteristic L []) (frame q (List.ofFn t))
  refine ⟨_,test_pnp hv (characteristic L []),X,fun q => ?_⟩
  change R.extendible q ↔ F q (X.eval q.length)
  rw [eval_X]
  exact extension_iff R hd q

theorem extension_ph (hd : R.Defines L) (hv : Verifiable R) : InPH R.extendible :=
  sigma_two_ph (extension_sigma hd hv)

theorem certified (hd : R.Defines L) (hv : Verifiable R) : PrefixSearch.Certified L :=
  ⟨R,hd,hv,extension_ph hd hv⟩

end PrefixSearch.Extension

end NPOracle
