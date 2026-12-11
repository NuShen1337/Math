import Paper.ParallelScoreModel
import Paper.Score
import Paper.Activation

namespace NPOracle

namespace ParallelScore

theorem batch_size (bound width : Nat) :
    Fintype.card (Address bound width) = (bound + 1) * (width + 1) := by simp [Address]

theorem score_batch_recovers {T : Type} {bound width : Nat}
    (cert : T → Prop) (score : T → Nat) (out : T → Transcript width) (best : T)
    (hb : cert best) (hbound : score best ≤ bound)
    (hmax : ∀ t, cert t → score t ≤ score best)
    (huniq : ∀ t, cert t → score best ≤ score t → out t = out best) :
    recover (answer (bound := bound) cert score out) = out best := by
  let a := answer (bound := bound) cert score out
  have good : bestCut a = score best := by
    apply Nat.le_antisymm
    · apply Finset.sup_le
      intro c _
      change (if a (c, none) then c.val else 0) ≤ score best
      cases h : a (c, none)
      · simp
      · have ht : ∃ t, cert t ∧ c.val ≤ score t :=
          (show ∃ t, cert t ∧ c.val ≤ score t ∧ True from
            @of_decide_eq_true _ (Classical.propDecidable _) h).imp
              (fun _ ht => ⟨ht.1, ht.2.1⟩)
        obtain ⟨t, hp, hc⟩ := ht
        simpa [h] using hc.trans (hmax t hp)
    · let c : Fin (bound + 1) := ⟨score best, Nat.lt_succ_of_le hbound⟩
      have ha : a (c, none) = true :=
        @decide_eq_true _ (Classical.propDecidable _) ⟨best, hb, Nat.le_refl _, trivial⟩
      have hc := Finset.le_sup (s := (Finset.univ : Finset (Fin (bound + 1))))
        (f := fun c => if a (c, none) then c.val else 0) (Finset.mem_univ c)
      change (if a (c, none) then c.val else 0) ≤ bestCut a at hc
      rw [ite_eq_left ha] at hc
      exact hc
  have hg : bestCut a < bound + 1 := good.symm ▸ Nat.lt_succ_of_le hbound
  change recover a = out best
  rw [recover, dite_eq_left hg]
  funext i
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have ht : ∃ t, cert t ∧ bestCut a ≤ score t ∧ out t i = true :=
      @of_decide_eq_true _ (Classical.propDecidable _) h
    obtain ⟨t, ht, hscore, hy⟩ := ht
    rw [good] at hscore
    simpa only [huniq t ht hscore] using hy
  · intro h
    exact @decide_eq_true _ (Classical.propDecidable _) ⟨best, hb, good.le, h⟩

private theorem omission_exists {n : Nat} {F : System n} {a b : Transcript n}
    (ha : Runs F a) (hb : Certified F b) (hne : a ≠ b) : ∃ i, Omitted a b i := by
  obtain ⟨i, hneq, hpre⟩ := first_disagreement hne
  have hx : a i = true := by
    cases h : a i
    · cases h' : b i
      · exact (hneq (h.trans h'.symm)).elim
      · have ho := hb i i.isLt h'
        rw [← hpre] at ho
        exact Bool.noConfusion (h.symm.trans ((ha i).mpr ho))
    · rfl
  have hy : b i = false := by
    cases h : b i
    · rfl
    · exact (hneq (hx.trans h.symm)).elim
  exact ⟨i, hx, hy⟩

/-- C4 at the finite witness interface. All score thresholds and all
positive projections are specified before any answer is read. -/
theorem signed_score_batch {n m : Nat} (G : SignedDAG n) (F : System n)
    (hF : Respects G F) (w : Fin n → Nat) (hw : WeightEquation G w)
    (out : Transcript n → Transcript m) :
    recover (answer (bound := total w) (Certified F) (score w) out) = out (run F) := by
  have ha := run_spec F
  apply score_batch_recovers _ _ _ _ (runs_certified ha) (score_le_weight _ _)
  · intro t ht
    have hh := score_margin hw hF ha ht
    omega
  · intro t ht hs
    have he : run F = t := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨i, hi⟩ := omission_exists ha ht hn
      have hterm := term_le_total (fun j => indicator (Omitted (run F) t j) 1) i
      rw [indicator_true hi] at hterm
      have hh := score_margin hw hF ha ht
      omega
    rw [he]

end ParallelScore

end NPOracle
