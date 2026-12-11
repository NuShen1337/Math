import Theoretical.Witness.RelativeNext
import Theoretical.Witness.RelativeEnumeration

namespace NPOracle.OracleDiagonal.Relative

namespace Search

open Polynomial

theorem trace (O : Oracle) {s q : Nat} (large : 16*q + 16 ≤ s)
    (k t r : Nat) (x a : Word) (len : x.length + k = q)
    (prev : a.headD false = (number x % 2 == 1))
    (time : 3*k+2 ≤ t) (rounds : k ≤ r) :
    run (step s) s O t r (node q k x a) =
      ((rankSearch (number x * 2^k) k).eval (fun cut => layerThreshold q cut O) % 2 == 1) := by
  induction k generalizing x a t r with
  | zero =>
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
    rw [hu,Nat.add_comm 2]
    change (a++[]).headD false = ((number x * 2^0) % 2 == 1)
    simpa using prev
  | succ k ih =>
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 3 ≤ t by omega)
    cases r with
    | zero => omega
    | succ r =>
      let b := layerThreshold q (mid x k) O
      rw [hu,Nat.add_comm 3,iteration large O u r k x a len]
      have rec_step := ih u r (x++[b]) [b] (by simp; omega)
        (last x b).symm (by omega) (by omega)
      rw [advance_prefix] at rec_step
      exact rec_step

theorem deterministic (O : Oracle) (w : Word) :
    search.deterministic O w = language O w := by
  let q := w.length
  let s := 16*q+16
  have eq : search.clock.eval w.length = s := by
    simp only [search,eval_add,eval_mul,eval_ofNat,eval_X,s,q]
  unfold Machine.deterministic
  rw [eq]
  change run (step s) s O (16*q+15+1) s ⟨⟨0,[w,[]]⟩,[]⟩ = orderedLayerLabel q O
  have e := start (s := s) (q := q) le_rfl w rfl
  conv => lhs; rw [run,e]
  have h := trace O (s := s) (q := q) le_rfl q (16*q+15) s [] [] (by simp)
    rfl (by omega) (by unfold s; omega)
  rw [show number [] = 0 from rfl,zero_mul] at h
  exact h

end Search

theorem adaptive (O : Oracle) : InAdaptive O (language O) :=
  ⟨Search.search,rfl,Search.deterministic O⟩

/-- The failure already occurs on unary inputs. A single finite
adaptive program works for every base oracle. -/
theorem separation :
    ∃ (O : Oracle) (L : Word → Bool), InAdaptive O L ∧ ¬ InSingleBatch O L := by
  obtain ⟨O,h⟩ := outside
  exact ⟨O,language O,adaptive O,h⟩

end NPOracle.OracleDiagonal.Relative
