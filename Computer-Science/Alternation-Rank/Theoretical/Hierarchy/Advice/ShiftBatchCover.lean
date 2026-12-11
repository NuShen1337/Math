import Theoretical.Hierarchy.Advice.ShiftBatchModel
import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksPacking
import Theoretical.Hierarchy.Advice.AdaptiveTapeXorTM
import Theoretical.Hierarchy.Advice.OracleAmplification
import Theoretical.Witness.WitnessProbability

namespace NPOracle.TodaExistential.Timed

open BitEmit SATQueryCertificate RawSATBatch BitOracleTime

namespace ShiftBatch

open AdaptiveSATBlocks

private def toBits (d : Nat) : Tape d ≃ Transcript d :=
  Equiv.arrowCongr (Equiv.refl _) (coinCode.symm.trans finTwoEquiv)

private theorem onto (s : Layout) : Function.Surjective (readTapes s) := by
  intro t
  obtain ⟨u,hu⟩ := readUniversal_onto s (t,fun _ _ => false,fun _ _ _ => false)
  exact ⟨(readPair (m := s.tapeSize)
    (n := s.shifts*s.slots + s.shifts*(s.slots*s.witness)) u).1,congrArg Prod.fst hu⟩

variable {d : Nat}

private theorem product (x : Transcript (rows d * span d)) (y : Transcript (span d))
    (i : Fin (rows d)) (j : Fin (trials d)) :
    toBits d ((readTapes (layout d) y * readShifts (layout d) x i) j) =
      offset x y i j := by
  funext k
  change finTwoEquiv (coinCode.symm (readTapes (layout d) y j k *
    readShifts (layout d) x i j k)) = _
  rw [AdaptiveTapeXorTM.encode_product]
  simp only [readShifts,readTapes,Equiv.symm_apply_apply,Equiv.apply_symm_apply,offset]
  rfl

private def values (f : Transcript d → Bool) (x : Transcript (rows d * span d))
    (y : Transcript (span d)) (i : Fin (rows d * trials d)) : Bool :=
  f (offset x y (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

private theorem row_value (f : Transcript d → Bool) (x : Transcript (rows d * span d))
    (y : Transcript (span d)) (i : Fin (rows d)) (j : Fin (trials d)) :
    readTable (values f x y) i j = f (offset x y i j) := by
  unfold readTable values
  rw [Equiv.symm_apply_apply]

private theorem gap (f : Transcript d → Bool) (b : Bool)
    (x : Transcript (rows d * span d)) (y : Transcript (span d)) :
    (∃ i : Fin (rows d), readTapes (layout d) y * readShifts (layout d) x i ∈
      majorityAccept (fun u => f (toBits d u) == b) (d+100)) ↔
    decision d b (values f x y) = true := by
  rw [decision,decide_eq_true_eq]
  apply exists_congr
  intro i
  have mem {T : Type} [Fintype T] (g : T → Bool) (k : Nat) (t : Fin (2*k) → T) :
      t ∈ majorityAccept g k ↔ k < repetitionErrors (fun u => g u = true) t := by
    simp [majorityAccept]
  refine (mem _ _ _).trans ?_
  simp only [repetitionErrors,row_value]
  apply iff_of_eq
  apply congrArg ((d+100) < ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [product]
  cases h : f (offset x y i j) <;> cases b <;> simp [indicator]

private theorem translate (f : Transcript d → Bool) (b : Bool) :
    CoversByShifts (majorityAccept (fun u => f (toBits d u) == b) (d+100)) (rows d) ↔
    ∃ x : Transcript (rows d * span d), ∀ y : Transcript (span d),
      decision d b (values f x y) = true := by
  constructor
  · rintro ⟨shifts,h⟩
    obtain ⟨x,rfl⟩ := readShifts_onto (layout d) shifts
    exact ⟨x,fun y => (gap f b x y).mp (h _)⟩
  · rintro ⟨x,h⟩
    refine ⟨readShifts (layout d) x,fun g => ?_⟩
    obtain ⟨y,rfl⟩ := onto (layout d) g
    exact (gap f b x y).mpr (h y)

theorem shift_iff (f : Transcript d → Bool) (a : Bool)
    (err : 3 * eventCount (Transcript d) (fun t => f t ≠ a) ≤ Fintype.card (Transcript d))
    (b : Bool) :
    b = a ↔ ∃ x : Transcript (rows d * span d), ∀ y : Transcript (span d),
      decision d b (values f x y) = true := by
  have card := Fintype.card_congr (toBits d)
  have size : Fintype.card (Tape d) ≤ 2^d := by simp [card,Transcript]
  have same : eventCount (Tape d) (fun t => (f (toBits d t) == b) ≠ (a == b)) =
      eventCount (Transcript d) (fun t => f t ≠ a) := by
    rw [eventCount_card,eventCount_card]
    apply Nat.card_congr
    apply (toBits d).subtypeEquiv
    intro t
    cases f (toBits d t) <;> cases b <;> cases a <;> decide
  have enough := majority_shift_cover_at d (d+100) size (by omega) (by omega)
    (fun t => f (toBits d t) == b) (a == b) (by rw [same,card]; exact err)
  rw [← translate, enough,beq_iff_eq]
  exact eq_comm

theorem both {O L : List Bool → Prop} (G : Generator) (p : Polynomial Nat)
    (good : ∀ w : List Bool, 3 * eventCount (Transcript (p.eval w.length)) (fun t =>
      characteristic O (G.generate (beforeInput w t)) ≠ characteristic L w) ≤
        Fintype.card (Transcript (p.eval w.length))) : (reduce G p).Both O L := by
  intro w b
  exact shift_iff (fun t => characteristic O (G.generate (beforeInput w t)))
    (characteristic L w) (good w) b

end ShiftBatch

end NPOracle.TodaExistential.Timed
