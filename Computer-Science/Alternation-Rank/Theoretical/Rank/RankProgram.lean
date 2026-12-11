import Theoretical.Rank.RankProgramModel
import Theoretical.Rank.RankTruncation

namespace NPOracle.RankTruncation

open BitEmit AdaptiveSATBlocks

namespace Program

variable (D : Program)

private theorem packed {m n : Nat} (f : Fin m → Transcript n) :
    ∃ b : Transcript (m*n), readTable b = f := by
  refine ⟨fun i => f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2,?_⟩
  funext i j
  simp [readTable]

theorem correct (h : D.Valid) (k : Nat) :
    (∃ e, D.accepts k e) ↔ D.reaches k := by
  rw [reaches,rank_certificate _ _ _ h]
  constructor
  · rintro ⟨e,zero,flip,chain,localOk⟩
    let z := readPair (m := (k+1)*D.q) (n := (k+1)*(D.q*D.size)) e
    refine ⟨readTable z.1,zero,flip,chain,fun a i _ yes =>
      ⟨readTable (readTable z.2 a) i,localOk a i yes⟩⟩
  · rintro ⟨v,zero,flip,chain,cert⟩
    have witnesses (a : Fin (k+1)) (i : Fin D.q) :
        ∃ y, v a i = true → D.verify i (history (v a) i) y = true := by
      by_cases hi : v a i = true
      · obtain ⟨y,hy⟩ := cert a i i.isLt hi
        exact ⟨y,fun _ => hy⟩
      · exact ⟨fun _ => false,fun h => (hi h).elim⟩
    choose y ok using witnesses
    choose rows hr using fun a => packed (y a)
    obtain ⟨x,hx⟩ := packed v
    obtain ⟨z,hz⟩ := packed rows
    have eq : readPair (m := (k+1)*D.q) (n := (k+1)*(D.q*D.size))
        (Fin.addCases x z) = (x,z) := by simp [readPair]
    refine ⟨Fin.addCases x z,?_⟩
    simp only [accepts,eq,hx,hz,hr]
    exact ⟨zero,flip,chain,ok⟩

theorem output_from_thresholds (h : D.Valid) {p : Nat}
    (reply : Transcript (p+1)) (hr : ∀ i, reply i = true ↔ D.reaches (i.val+1)) (c : Bool) :
    (reply (Fin.last p) = true ↔ D.reaches (p+1)) ∧
    result D.bottom reply c =
      @ite Bool (D.reaches (p+1)) (Classical.propDecidable _) c D.answer := by
  obtain ⟨r,hrank⟩ := rank_exists _ _ _ h
  obtain ⟨tail,answer⟩ := readout h hrank reply hr c
  have over : p < r ↔ D.reaches (p+1) := tail.symm.trans (hr _)
  refine ⟨hr _,?_⟩
  unfold bottom Program.answer
  rw [answer]
  by_cases e : p < r
  · rw [ite_eq_left e,ite_eq_left (over.mp e)]
  · rw [ite_eq_right e,ite_eq_right (mt over.mpr e)]

end Program

end NPOracle.RankTruncation
