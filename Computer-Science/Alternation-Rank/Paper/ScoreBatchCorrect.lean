import Paper.ScoreBatchModel

namespace NPOracle.ScoreBatch

open BitEmit BitOracleTime RawSATBatch AdaptiveSATBlocks

namespace Instance

variable {n l : Nat} (D : Instance n l)

theorem reads (i : Fin n) (j : Fin 3) :
    readTable D.replies i j = true ↔ ∃ y, D.test i j y := by
  simp [readTable,replies]

theorem unique_iff (i : Fin n) (b : Bool) :
    uniqueAt D.replies i b = true ↔
      (∃ y, D.eligible i y) ∧ ∀ y, D.eligible i y → D.out y = b := by
  have feasible : readTable D.replies i (0 : Fin 3) = true ↔ ∃ y, D.eligible i y := by
    simp [reads,test]
  have bit (a : Bool) : readTable D.replies i (if a then (2 : Fin 3) else 1) = true ↔
      ∃ y, D.eligible i y ∧ D.out y = a := by
    cases a <;> simp [reads,test]
  have opp : (if b then (1 : Fin 3) else 2) = if !b then 2 else 1 := by cases b <;> rfl
  rw [uniqueAt,opp,Bool.and_eq_true,Bool.and_eq_true,feasible,bit,Bool.not_eq_true',
    ← Bool.not_eq_true,bit]
  constructor
  · rintro ⟨⟨h,_⟩,no⟩
    refine ⟨h,fun y hy => ?_⟩
    by_contra ne
    exact no ⟨y,hy,by cases b <;> cases e : D.out y <;> simp_all⟩
  · rintro ⟨⟨y,hy⟩,same⟩
    refine ⟨⟨⟨y,hy⟩,y,hy,same y hy⟩,?_⟩
    rintro ⟨z,hz,e⟩
    rw [same z hz] at e
    cases b <;> contradiction

theorem found_iff (b : Bool) : found D.replies b = true ↔ D.separates b := by
  simp only [found,decide_eq_true_eq,unique_iff,separates]

theorem agrees {b v : Bool} (h : D.separates b) (g : D.separates v) : b = v := by
  obtain ⟨i,⟨x,hx⟩,a⟩ := h
  obtain ⟨j,⟨y,hy⟩,z⟩ := g
  rcases le_total (D.cut i) (D.cut j) with le|le
  · exact (a y ⟨hy.1,le.trans hy.2⟩).symm.trans (z y hy)
  · exact (a x hx).symm.trans (z x ⟨hx.1,le.trans hx.2⟩)

theorem decoded (b : Bool) : decode D.replies = some b ↔ D.separates b := by
  unfold decode
  split
  · rename_i h
    have sep := (D.found_iff _).mp h
    exact ⟨fun e => Option.some.inj e ▸ sep,fun g => congrArg some (D.agrees sep g)⟩
  · rename_i h
    cases b <;> simp [← found_iff,h]

theorem highest (i : Fin n) (ok : ∃ y, D.eligible i y)
    (top : ∀ j, (∃ y, D.eligible j y) → D.cut j ≤ D.cut i) (b : Bool) :
    decode D.replies = some b ↔ uniqueAt D.replies i b = true := by
  rw [decoded,unique_iff]
  constructor
  · rintro ⟨j,hj,same⟩
    exact ⟨ok,fun y hy => same y ⟨hy.1,(top j hj).trans hy.2⟩⟩
  · exact fun h => ⟨i,h⟩

theorem sound {b v : Bool} (h : D.maximum b) (acc : decode D.replies = some v) : b = v := by
  obtain ⟨x,cert,out,best⟩ := h
  obtain ⟨i,⟨y,hy⟩,same⟩ := (D.decoded v).mp acc
  exact out.symm.trans (same x ⟨cert,hy.2.trans (best y hy.1)⟩)

end Instance

end NPOracle.ScoreBatch
