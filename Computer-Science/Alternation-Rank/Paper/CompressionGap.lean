import Paper.CompleteNegative
import Paper.CompressionModel
import Paper.OptimalCertifiedRank
import Mathlib.Data.Fin.Tuple.Basic

namespace NPOracle

namespace CompressionGap

variable {d : Nat}

private theorem control_off {x : Transcript (d + 1)} (h : Certified (uncompressed d) x) :
    x 0 = false := by
  cases hx : x 0
  · rfl
  · obtain ⟨hn, _⟩ := h 0 (Nat.succ_pos _) hx
    exact (Nat.lt_irrefl _ hn).elim

private theorem reduced_control_off {x : Transcript (d + 1)} (h : Certified (reduced d) x) :
    x 0 = false := by
  cases hx : x 0
  · rfl
  · exact (Nat.lt_irrefl _ (h 0 (Nat.succ_pos _) hx)).elim

private theorem certified_control_off {x : Transcript (d + 1)} (hx : x 0 = false) :
    Certified (uncompressed d) x := by
  intro i _ hi
  have hp : i.val ≠ 0 := by
    intro hz
    have he : i = (0 : Fin (d + 1)) := Fin.ext hz
    exact Bool.noConfusion (hx.symm.trans (he ▸ hi))
  exact ⟨Nat.pos_of_ne_zero hp, Or.inl hx⟩

theorem same_certificates (d : Nat) : SameCertificates (uncompressed d) (reduced d) := by
  intro x
  constructor
  · intro h i _ hi
    have hx := control_off h
    have hp : i.val ≠ 0 := by
      intro hz
      have he : i = (0 : Fin (d + 1)) := Fin.ext hz
      exact Bool.noConfusion (hx.symm.trans (he ▸ hi))
    exact Nat.pos_of_ne_zero hp
  · intro h
    exact certified_control_off (reduced_control_off h)

theorem full_respects (d : Nat) : Respects (fullGraph d) (uncompressed d) := by
  intro i p q hle h
  obtain ⟨hi, h⟩ := h
  refine ⟨hi, ?_⟩
  by_cases halt : 1 < i.val
  · have hfalse (j : Fin i.val) (hp : p j = false) : q j = false := by
      cases hq : q j
      · rfl
      · exact Bool.noConfusion (hp.symm.trans ((hle j).2 halt hq))
    exact h.elim (fun hz => Or.inl (hfalse _ hz)) (fun hs => Or.inr (fun j hj => hfalse _ (hs j hj)))
  · right
    intro j hj
    have := j.isLt
    omega

theorem reduced_respects (d : Nat) : Respects (emptyGraph d) (reduced d) :=
  fun _ _ _ _ h => h

/-- Every negative edge in the full-history graph is necessary. -/
theorem full_graph_le_semantic (G : SignedDAG (d + 1))
    (hG : ContainsSemanticSigns G (uncompressed d)) :
    ∀ i j, (fullGraph d).neg i j → G.neg i j := by
  classical
  intro i j hn
  change 1 < i.val at hn
  have hpos : 0 < i.val := by omega
  by_cases hj : j.val = 0
  · let p : History i := fun _ => true
    let q : History i := fun k => decide (k ≠ j)
    have h₁ : ¬ uncompressed d i p := by
      rintro ⟨_, hb | hd⟩
      · cases hb
      · have hc := hd ⟨1, hn⟩ (Nat.succ_pos 0)
        cases hc
    have h₂ : uncompressed d i q :=
      ⟨hpos, Or.inl (by simp [q, show (⟨0, hpos⟩ : Fin i.val) = j from Fin.ext hj.symm])⟩
    exact (hG i p q j (fun k hk => by simp [p, q, hk]) h₁ h₂).2 rfl (by simp [q])
  · let p : History i := fun k => decide (k.val = 0 ∨ k = j)
    let q : History i := fun k => decide (k.val = 0)
    have h₁ : ¬ uncompressed d i p := by
      rintro ⟨hi, hb | hd⟩
      · simp [p] at hb
      · have hc := hd j (Nat.pos_of_ne_zero hj)
        simp [p] at hc
    have h₂ : uncompressed d i q := ⟨hpos, Or.inr (fun k hk => by
      simp [q, Nat.ne_of_gt hk])⟩
    exact (hG i p q j (fun k hk => by simp [p, q, hk]) h₁ h₂).2 (by simp [p]) (by simp [q, hj])

private theorem history_tail (x : Transcript (d + 1)) (i : Fin d) (j : Fin i.val) :
    history (Fin.tail x) i j = history x i.succ
      ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := rfl

private theorem compatible_tail {x y : Transcript (d + 1)} (hx : x 0 = false) (hy : y 0 = false) :
    Compatible (fullGraph d) x y ↔ Compatible (CompleteNegative d) (Fin.tail x) (Fin.tail y) := by
  constructor
  · intro h i hi hp
    apply h i.succ hi
    intro j
    refine ⟨fun hp => hp.elim, fun _ ht => ?_⟩
    by_cases hj : j.val = 0
    · have he : (⟨j.val, Nat.lt_trans j.isLt i.succ.isLt⟩ : Fin (d + 1)) = 0 := Fin.ext hj
      change y ⟨j.val, _⟩ = true at ht
      rw [he, hy] at ht
      cases ht
    · let j' : Fin i.val := ⟨j.val - 1, by have := j.isLt; change j.val < i.val + 1 at this; omega⟩
      have hidx : j = (⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ : Fin i.succ.val) := by
        apply Fin.ext
        dsimp [j']
        omega
      rw [hidx] at ht ⊢
      exact (hp j').2 trivial ht
  · intro h i
    refine Fin.cases ?_ ?_ i
    · intro hi _
      rw [hx] at hi
      cases hi
    · intro i hi hp
      apply h i hi
      intro j
      refine ⟨fun he => he.elim, fun _ ht => ?_⟩
      have hneg : (fullGraph d).neg i.succ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
        change 1 < i.val + 1
        have := j.isLt
        omega
      exact (hp ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).2 hneg ht

private theorem rank_tail (d k : Nat) :
    RankAtLeast (fullGraph (d + 1)) (lastBit d) (uncompressed (d + 1)) k ↔
      RankAtLeast (CompleteNegative (d + 1)) (fun x => x (Fin.last d)) (topSystem (d + 1)) k := by
  have htop : Respects (CompleteNegative (d + 1)) (topSystem (d + 1)) :=
    fun _ _ _ _ _ => trivial
  rw [rank_certificate _ _ _ (full_respects _) _, rank_certificate _ _ _ htop _]
  constructor
  · rintro ⟨v, hv, ha, hc, hcert⟩
    exact ⟨fun i => Fin.tail (v i), congrArg Fin.tail hv, ha,
      fun i j hij => (compatible_tail (control_off (hcert i)) (control_off (hcert j))).mp (hc i j hij),
      fun _ _ _ _ => trivial⟩
  · rintro ⟨v, hv, ha, hc, _⟩
    refine ⟨fun i => Fin.cons false (v i), ?_, ?_, ?_, ?_⟩
    · change Fin.cons false (v 0) = zeroTranscript (d + 2)
      rw [hv]
      funext i
      exact Fin.cases (by rfl) (fun _ => by simp [zeroTranscript]) i
    · intro j
      change Fin.cons (α := fun _ => Bool) false (v j.castSucc) (Fin.last (d + 1)) ≠
        Fin.cons (α := fun _ => Bool) false (v j.succ) (Fin.last (d + 1))
      rw [show Fin.last (d + 1) = (Fin.last d).succ from rfl, Fin.cons_succ, Fin.cons_succ]
      exact ha j
    · intro i j hij
      apply (compatible_tail (Fin.cons_zero ..) (Fin.cons_zero ..)).mpr
      simpa using hc i j hij
    · exact fun _ => certified_control_off (Fin.cons_zero ..)

theorem uncompressed_rank (d : Nat) :
    IsRank (fullGraph (d + 1)) (lastBit d) (uncompressed (d + 1)) (2 ^ (d + 1) - 1) := by
  have hr := complete_negative_change_count (d + 1) (fun x => x (Fin.last d))
  simp_rw [binaryTranscript_last, prefixChanges_parity] at hr
  exact ⟨(rank_tail d _).mpr hr.1, fun k hk => hr.2 k ((rank_tail d k).mp hk)⟩

private theorem empty_compatible (x y : Transcript (d + 1)) :
    Compatible (emptyGraph d) x y ↔ ∀ i, x i = true → y i = true :=
  ⟨fun h i hi => h i hi (fun _ => ⟨False.elim, False.elim⟩), fun h i hi _ => h i hi⟩

theorem reduced_rank (d : Nat) :
    IsRank (emptyGraph (d + 1)) (lastBit d) (reduced (d + 1)) 1 := by
  constructor
  · apply (rank_certificate _ _ _ (reduced_respects _) _).mpr
    let v : Fin (1 + 1) → Transcript (d + 2) :=
      Fin.cases (zeroTranscript _) (fun _ i => i.val != 0)
    refine ⟨v, rfl, ?_, ?_, ?_⟩
    · intro j
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      subst j
      change zeroTranscript (d + 2) (Fin.last (d + 1)) ≠
        ((Fin.last (d + 1)).val != 0)
      simp [zeroTranscript]
    · intro i j hij
      have hi : i = 0 := Fin.ext (by
        change i.val = 0
        have := j.isLt
        change i.val < j.val at hij
        omega)
      subst i
      intro l hl
      cases hl
    · intro j
      refine Fin.cases ?_ (fun _ => ?_) j
      · intro i _ hi
        cases hi
      · intro i _ hi
        have hn : i.val ≠ 0 := by simpa [v] using hi
        exact Nat.pos_of_ne_zero hn
  · intro k hk
    obtain ⟨v, hzero, ha, hc, _⟩ := (rank_certificate _ _ _ (reduced_respects _) _).mp hk
    by_cases h : k ≤ 1
    · exact h
    · let i : Fin k := ⟨0, by omega⟩
      let j : Fin k := ⟨1, by omega⟩
      have heq : i.succ = j.castSucc := Fin.ext rfl
      have hfalse : lastBit d (v i.castSucc) = false := by
        change lastBit d (v 0) = false
        rw [hzero]
        rfl
      have hone : lastBit d (v i.succ) = true := by
        have hn := ha i
        rw [hfalse] at hn
        cases hb : lastBit d (v i.succ)
        · exact (hn hb.symm).elim
        · rfl
      have hnext := (empty_compatible _ _).mp (hc j.castSucc j.succ (by
        change j.val < j.val + 1
        omega))
      have hnext₁ : lastBit d (v j.succ) = true := hnext (Fin.last (d + 1)) (heq ▸ hone)
      exact ((ha j) ((heq ▸ hone).trans hnext₁.symm)).elim

theorem compression_rank_gap (d : Nat) :
    SameCertificates (uncompressed (d + 1)) (reduced (d + 1)) ∧
      IsRank (fullGraph (d + 1)) (lastBit d) (uncompressed (d + 1)) (2 ^ (d + 1) - 1) ∧
      IsRank (emptyGraph (d + 1)) (lastBit d) (reduced (d + 1)) 1 :=
  ⟨same_certificates _, uncompressed_rank d, reduced_rank d⟩

theorem compression_is_completion (d : Nat) :
    Completion (emptyGraph d) (uncompressed d) = reduced d := by
  have hagree := same_certificates_agree (same_certificates d)
  have hbound := completion_minimal (G := emptyGraph d) (reduced_respects d) hagree
  funext i p
  apply propext
  refine ⟨hbound i p, fun hi => ?_⟩
  refine ⟨zeroTranscript _, fun j _ h => Bool.noConfusion h, ⟨hi, Or.inl rfl⟩,
    fun j => ⟨False.elim, False.elim⟩⟩

theorem compression_optimal_rank (d : Nat) :
    IsOptimalCertifiedRank (uncompressed (d + 1)) (lastBit d) 1 := by
  have he := same_certificates (d + 1)
  have hrel : RelativeValid (emptyGraph (d + 1)) (uncompressed (d + 1)) :=
    (completion_iff _ _).2.mpr ⟨reduced _, reduced_respects _, he⟩
  refine ⟨⟨emptyGraph _, hrel, ?_⟩, fun G l hv hl => ?_⟩
  · rw [compression_is_completion]
    exact reduced_rank d
  · have he' : SameCertificates (uncompressed (d + 1)) (Completion G (uncompressed (d + 1))) :=
      fun x => agreement_preserves_prefixes (completion_agrees hv) x (d + 2)
    have htrue : lastBit d (run (Completion G (uncompressed (d + 1)))) = true := by
      rw [← run_depends_on_certificates he', run_depends_on_certificates he]
      exact ((run_spec _) (Fin.last (d + 1))).mpr (by
        change 0 < d + 1
        omega)
    have hpar := rank_output completion_respects hl
    by_cases hzero : l = 0
    · have hfalse : lastBit d (run (Completion G (uncompressed (d + 1)))) = false := by
        simpa [hzero, lastBit, zeroTranscript] using hpar
      exact Bool.noConfusion (htrue.symm.trans hfalse)
    · omega

end CompressionGap

end NPOracle
