import Paper.EmptyBisectionModel
import Paper.EmptyRawNP
import Paper.EmptySearch
import Theoretical.Rank.RankBisectionTM

namespace NPOracle.EmptyRaw

open NegativeSharp NegativeRaw ThresholdEncoding SATQueryCertificate BitEmit ProjectionBucket
open StateTransition TodaExistential.Timed

private theorem clipped (m k : Nat) :
    (∑ i : Fin m, if decide (i.val < k) then 1 else 0) = min m k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem translate_clock : Writes id translate := by
  obtain ⟨hw,hb,_⟩ := fields (Writes.input (id : List Bool → List Bool))
  let m := fun u => D0.width (instanceWord u) + 1
  let k := fun u => readNat (cutWord u)
  have hm : Counts id m := (uniform0.width.pull instanceWord hw).add (Counts.constant _ 1)
  have bin : Writes id (fun u => lowBits (cutWord u).length (k u)) := by
    refine (hb.map BitEmit.reverse).eq fun u => ?_
    unfold k readNat
    rw [← bits,encode_binaryValue]
    simp
  have wide := hm.add hb.length
  have right := lowBits_resize wide bin (fun _ => binary_bound _)
  have left := lowBits_of_counts (wide.row m) (Counts.column id m)
  have lt := lowBits_lt left (right.row m)
    (fun z => lt_trans z.2.isLt (lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_two_pow_self)))
    (fun z => lt_of_lt_of_le (binary_bound _) (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))
  have hk := (hm.filter (fun u i => decide (i.val < k u)) lt).same (fun u => clipped (m u) (k u))
  exact hw.pair hk.unary

theorem rounds_clock : Counts id rounds := by
  have h := (uniform0.width.add (Counts.constant _ 1)).clog
  refine (h.add ((Counts.constant _ 1).sub uniform0.width)).same fun w => ?_
  unfold rounds
  generalize D0.width w = n
  by_cases hn : n = 0
  · simp [hn]
  have lo : n.log2 < Nat.clog 2 (n+1) := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (Nat.lt_succ_of_le (Nat.log2_self_le hn))
  have hi : Nat.clog 2 (n+1) ≤ n.log2 + 1 := Nat.clog_le_of_le_pow (Nat.lt_log2_self (n := n))
  omega

private theorem framed_iff (w : List Bool) (k : Nat) :
    language (frame w (unary k)) ↔
      RankAtLeast (EmptyIndependent.empty (D0.width w)) (D0.eval w) (topSystem _) k := by
  constructor
  · rintro ⟨v,r,e,h⟩
    have hw (x : List Bool) (j : Nat) : instanceWord (frame x (unary j)) = x := by
      simp [instanceWord,frame,List.append_assoc,CountAccess.argument_eq,CountAccess.index_eq]
    have eq := congrArg instanceWord e
    rw [hw,hw] at eq
    subst v
    have := congrArg List.length e
    simp [frame] at this
    exact this.symm ▸ h
  · exact fun h => ⟨_,_,rfl,h⟩

theorem query (w bits : List Bool) :
    answer (header w ++ bits) = EmptySearch.threshold (D0.eval w) (topSystem _) (readNat bits) := by
  unfold answer EmptySearch.threshold
  apply decide_eq_decide.mpr
  have e : header w ++ bits = frame w bits := by simp [header,frame]
  have hw : instanceWord (frame w bits) = w := by
    simp [instanceWord,frame,List.append_assoc,CountAccess.argument_eq,CountAccess.index_eq]
  have hb : cutWord (frame w bits) = bits := by
    simp [cutWord,frame,List.append_assoc,CountAccess.argument_eq,CountAccess.index_eq]
  rw [e,translate,hw,hb,framed_iff]
  by_cases h : readNat bits ≤ D0.width w + 1
  · rw [min_eq_right h]
  rw [min_eq_left (by omega)]
  constructor <;> intro hr <;>
    have := EmptySearch.positive_bound (G := EmptyIndependent.empty _) (fun _ _ => id) hr <;> omega

theorem core_clock : ∃ p : Polynomial Nat, ∀ w : List Bool,
    RankBisectionTM.timeBound (header w) [] (rounds w) ≤ p.eval w.length := by
  obtain ⟨p,hp⟩ := rounds_clock.bound
  refine ⟨12 * (p+1) * (2 * Polynomial.X + p + 3),fun w => ?_⟩
  have h : rounds w ≤ p.eval w.length := hp w
  simp only [RankBisectionTM.timeBound,header,frame,List.length_append,unary_length,
    List.length_nil,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_ofNat]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

theorem core (w : List Bool) :
    ∃ c, Nonempty (EvalsToInTime (RankBisectionTM.step answer)
      (RankBisectionTM.start (header w) (rounds w)) (some c)
      (RankBisectionTM.timeBound (header w) [] (rounds w))) ∧
      RankBisectionTM.step answer c = none ∧ (c.stk .output).length = rounds w ∧
      IsRank (EmptyIndependent.empty (D0.width w)) (D0.eval w) (topSystem _)
        (readNat (c.stk .output)) := by
  obtain ⟨run,halt,out⟩ := RankBisectionTM.run_bisection answer (header w) (rounds w)
  refine ⟨_,run,halt,by simp [out,RankBisectionTM.searchBits_length],?_⟩
  rw [out,RankBisectionTM.searchBits_eval _ _ _ _ (query w)]
  exact (EmptySearch.recover (F := topSystem _) (fun _ _ _ _ _ => trivial) (D0.eval w)).2

end NPOracle.EmptyRaw
