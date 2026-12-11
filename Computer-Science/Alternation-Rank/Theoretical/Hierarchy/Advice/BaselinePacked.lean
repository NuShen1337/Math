import Paper.Baseline
import Paper.ProjectionBucketModel
import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksModel
import Theoretical.Hierarchy.Advice.BatchSATCertificateModel
import Theoretical.Witness.WitnessProbability

namespace NPOracle.Baseline

open AdaptiveSATBlocks BatchAdvice ProjectionBucket

variable {m n l : Nat}

def verify (R : Transcript n → Transcript l → Prop) (cut : Nat)
    (s : Transcript (m*n)) (e : Transcript (m+m*l)) : Prop :=
  let z := readPair (m := m) (n := m*l) e
  (∀ i, z.1 i = true → R (readTable s i) (readTable z.2 i)) ∧ cut ≤ countBits z.1

theorem verify_iff (R : Transcript n → Transcript l → Prop) (a : ℝ) (cut : Nat)
    (threshold : ∀ j : Nat, cut ≤ j ↔ a * m ≤ (j : ℝ)) (s : Transcript (m*n)) :
    (∃ e, verify R cut s e) ↔ accepts R a (readTable s) := by
  have cnt (p : Transcript m) : countBits p = (Finset.univ.filter (fun i => p i = true)).card := by
    rw [countBits,List.sum_ofFn,Finset.card_eq_sum_ones,Finset.sum_filter]
  constructor
  · rintro ⟨e,valid,size⟩
    let z := readPair (m := m) (n := m*l) e
    exact ⟨z.1,readTable z.2,valid,(threshold _).mp ((cnt z.1) ▸ size)⟩
  · rintro ⟨pick,proof,valid,size⟩
    let flat := (blocks m l).symm proof
    have pair : readPair (m := m) (n := m*l) (Fin.addCases pick flat) = (pick,flat) := by
      simp [readPair]
    have rows : readTable flat = proof := (blocks m l).apply_symm_apply proof
    refine ⟨Fin.addCases pick flat,?_⟩
    simp only [verify,pair,rows,cnt,threshold]
    exact ⟨valid,size⟩

private theorem transfer (bad : (Fin m → Transcript n) → Prop) :
    eventCount (Transcript (m*n)) (fun s => bad (readTable s)) = eventCount _ bad := by
  change eventCount _ (fun s => bad (blocks m n s)) = _
  rw [eventCount_card,eventCount_card,Nat.card_congr ((blocks m n).subtypeEquivOfSubtype (p := bad))]

theorem packed_two_sided (R : Bool → Transcript n → Transcript l → Prop) (truth : Bool)
    (a : ℝ) (k cut : Nat) (pos : 0 < k)
    (threshold : ∀ j : Nat, cut ≤ j ↔ a * ((3*k^2 : Nat) : ℝ) ≤ (j : ℝ))
    (high : a + 1 / (k : ℝ) ≤ rate (R truth))
    (low : rate (R (!truth)) ≤ a - 1 / (k : ℝ)) :
    3 * eventCount (Transcript ((3*k^2)*n)) (fun s => ¬∃ e, verify (R truth) cut s e) ≤
      Fintype.card (Transcript ((3*k^2)*n)) ∧
    3 * eventCount (Transcript ((3*k^2)*n)) (fun s => ∃ e, verify (R (!truth)) cut s e) ≤
      Fintype.card (Transcript ((3*k^2)*n)) := by
  simp only [verify_iff _ a cut threshold]
  rw [transfer (m := 3*k^2) (fun x => ¬accepts (R truth) a x),
    transfer (m := 3*k^2) (accepts (R (!truth)) a),Fintype.card_congr (blocks (3*k^2) n)]
  exact two_sided R truth a k pos high low

end NPOracle.Baseline
