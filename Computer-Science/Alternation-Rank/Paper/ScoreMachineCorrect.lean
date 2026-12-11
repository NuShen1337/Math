import Paper.ScoreMachineModel
import Paper.ScoreRecord
import Paper.Height

namespace NPOracle.ScoreMachine

open RankTruncation BitEmit BitOracleTime RawSATBatch AdaptiveSATBlocks

variable {m p : Nat} (D : Program) (g : Transcript D.q → Transcript m)

noncomputable def value := score (pathWeight D.graph) (run D.system)

def flags (v : Transcript D.q) : Transcript (m+1) := Fin.cons true (g v)

def pass (i : Fin (p+1)) (j : Fin (m+1)) (e : Transcript D.recordBits) : Prop :=
  D.recordAccepts e ∧ i.val ≤ score (pathWeight D.graph) (D.recordVector e) ∧
    flags D g (D.recordVector e) j = true

theorem exact_pass (i : Fin (p+1)) (j : Fin (m+1)) :
    (∃ e, pass D g i j e) ↔
    ∃ v, Certified D.system v ∧ i.val ≤ score (pathWeight D.graph) v ∧ flags D g v j = true := by
  constructor
  · rintro ⟨e,h,a,b⟩
    exact ⟨_,(D.record_iff _).mp ⟨e,h,rfl⟩,a,b⟩
  · rintro ⟨v,h,a,b⟩
    obtain ⟨e,he,rfl⟩ := (D.record_iff v).mpr h
    exact ⟨e,he,a,b⟩

theorem feasible (valid : D.Valid) (i : Fin (p+1)) :
    (∃ e, pass D g i 0 e) ↔ i.val ≤ value D := by
  rw [exact_pass D g i 0]
  constructor
  · rintro ⟨v,h,a,_⟩
    have margin := score_margin (pathWeight_equation _) valid (run_spec _) h
    unfold value
    omega
  · intro h
    exact ⟨_,runs_certified (run_spec _),h,by simp [flags]⟩

theorem optimal (valid : D.Valid) (h : value D ≤ p) (j : Fin m) :
    (∃ e, pass D g (p := p) ⟨value D,Nat.lt_succ_of_le h⟩ j.succ e) ↔
      g (run D.system) j = true := by
  rw [exact_pass]
  constructor
  · rintro ⟨v,hv,a,b⟩
    have eq : run D.system = v := by
      by_contra ne
      have lt := drop_decreases (pathWeight_equation D.graph)
        ⟨ne,D.system,valid,run_spec _,hv⟩
      change score (pathWeight D.graph) (run D.system) ≤ _ at a
      omega
    simpa [flags,← eq] using b
  · intro b
    exact ⟨_,runs_certified (run_spec _),le_rfl,by simpa [flags] using b⟩

end NPOracle.ScoreMachine
