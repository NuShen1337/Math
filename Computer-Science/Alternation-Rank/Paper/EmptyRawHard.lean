import Paper.NegativeRawDirect
import Theoretical.Rank.RankTruncation
import Paper.EmptyRawModel

namespace NPOracle.EmptyRaw

open NegativeRaw BitEmit SATQueryCertificate ThresholdEncoding TodaExistential.Timed

/-- With just one transition the compatibility test starts from zero,
so no signed edge can block it. -/
theorem one_transfer {n : Nat} (G H : SignedDAG n) (g : Transcript n → Bool) :
    RankAtLeast G g (topSystem n) 1 → RankAtLeast H g (topSystem n) 1 := by
  rintro ⟨_,v,start,flip,_⟩
  apply (rank_certificate H g _ (fun _ _ _ _ _ => trivial) 1).mpr
  refine ⟨v,start,flip,?_,fun _ _ _ _ => trivial⟩
  intro a b lt
  have ha : a = 0 := Fin.ext (by change a.val = 0; omega)
  rw [ha,start]
  intro i hi
  contradiction

theorem one_iff (w : List Bool) :
    RankAtLeast (EmptyIndependent.empty (D0.width w)) (D0.eval w) (topSystem _) 1 ↔
      0 < NegativeSharp.flips D0 w := by
  have h := RankTruncation.threshold_iff (NegativeSharp.rank D0 w) (0 : Fin 1)
  simp only [RankTruncation.thresholds,Fin.val_zero,decide_eq_true_eq] at h
  rw [h]
  exact ⟨one_transfer _ _ _,one_transfer _ _ _⟩

private theorem frame_inj {v w : List Bool} {j k : Nat}
    (e : frame v (unary j) = frame w (unary k)) : v = w ∧ j = k := by
  have h := congrArg readUnary e
  simp only [frame,List.append_assoc,readUnary_encode,Option.some.injEq,Prod.mk.injEq] at h
  have same := congrArg (List.take v.length) h.2
  rw [List.take_left,h.1,List.take_left] at same
  subst w
  have he := congrArg List.length h.2
  simp only [List.length_append,unary_length] at he
  exact ⟨rfl,by omega⟩

theorem instance_hard {L : List Bool → Prop} (np : InNP L) :
    ∃ G : Generator, ∀ w, (BinaryResidue.readParityCircuit (G.generate w)).isSome = true ∧
      (RankAtLeast (EmptyIndependent.empty (D0.width (G.generate w))) (D0.eval (G.generate w))
        (topSystem _) 1 ↔ L w) := by
  obtain ⟨P,total,rfl⟩ := np
  obtain ⟨G,hG⟩ := NegativeRaw.reduce (f := P.count) ⟨P,total,rfl⟩
  refine ⟨G,fun w => ⟨(hG w).2,?_⟩⟩
  rw [one_iff,(hG w).1]
  classical
  simp [WitnessProblem.count,WitnessProblem.language,eventCount,Finset.card_pos,Finset.Nonempty]

theorem hard {L : List Bool → Prop} (np : InNP L) :
    ∃ R : Generator, ∀ w, language (R.generate w) ↔ L w := by
  obtain ⟨G,hG⟩ := instance_hard np
  have hw : Writes id G.generate := ⟨G,fun _ => rfl⟩
  obtain ⟨R,hR⟩ := hw.pair (Writes.fixed _ (unary 1))
  refine ⟨R,fun w => ?_⟩
  specialize hR w
  simp only [id_eq] at hR
  rw [hR,← (hG w).2]
  constructor
  · rintro ⟨v,k,e,h⟩
    obtain ⟨rfl,rfl⟩ := frame_inj e
    exact h
  · exact fun h => ⟨_,1,rfl,h⟩

end NPOracle.EmptyRaw
