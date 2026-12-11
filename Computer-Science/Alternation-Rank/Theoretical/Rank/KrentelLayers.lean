import Theoretical.Rank.KrentelLayersModel
import Theoretical.Machines.Core.Blocks
import Mathlib.Data.Finset.Sort

namespace NPOracle.KrentelLayers
open EmptyIndependent (empty)
variable {k n : Nat} {V : Tests k n}

theorem read_opening (i : Fin k) (y : Transcript n) : read (opening i y) i = y := by
  funext j
  simp [read,opening,wire,activeRow]

theorem output_iff {x : Transcript (width k n)} :
    output V x = true ↔ ∃ i y, x = opening i y ∧ V i y = true := by
  rw [output,decide_eq_true_eq]
  constructor
  · exact fun ⟨i,h⟩ => ⟨i,_,h⟩
  · rintro ⟨i,y,rfl,h⟩
    exact ⟨i,by rw [read_opening]; exact ⟨rfl,h⟩⟩

theorem enter (i : Fin k) (y : Transcript n) : opening i y (wire i 0 0) = true := by
  simp [opening,wire,activeRow]

theorem exit_bit (i : Fin k) (y : Transcript n) : opening i y (wire i 0 1) = false := by
  simp [opening,wire,activeRow]

theorem zero (V : Tests k n) : output V (zeroTranscript _) = false := by
  by_contra! h
  obtain ⟨i,y,e,_⟩ := output_iff.mp (Bool.eq_true_of_not_eq_false h)
  have := enter i y
  rw [← e] at this
  contradiction

theorem closed (V : Tests k n) (i : Fin k) : output V (closing n i) = false := by
  by_contra! h
  obtain ⟨j,y,e,_⟩ := output_iff.mp (Bool.eq_true_of_not_eq_false h)
  have a := enter j y
  have b := exit_bit j y
  rw [← e] at a b
  simp [closing,wire] at a b
  omega

theorem top (V : Tests k n) : output V (run (topSystem _)) = false := by
  by_contra! h
  obtain ⟨i,y,e,_⟩ := output_iff.mp (Bool.eq_true_of_not_eq_false h)
  have hb := exit_bit i y
  rw [← e, ((run_spec _) _).mpr trivial] at hb
  contradiction

private theorem mono {m : Nat} {x y : Transcript m} (h : Compatible (empty m) x y)
    (i : Fin m) : x i = true → y i = true :=
  fun hx => h i hx (fun _ => ⟨fun hp => hp.elim,fun hn => hn.elim⟩)

theorem rigid {i : Fin k} {y z : Transcript n}
    (h : Compatible (empty _) (opening i y) (opening i z)) : y = z := by
  funext j
  have a := mono h (wire i j.succ 0)
  have b := mono h (wire i j.succ 1)
  simp [opening,wire,activeRow] at a b
  cases hy : y j
  · exact (b hy).symm
  · exact (a hy).symm

private theorem upper {l : Nat}
    (h : IndependentBlocks (empty _) (output V) (topSystem _) l) : l ≤ (sat V).card := by
  obtain ⟨b,legal,before⟩ := h
  have op (a : Fin l) : ∃ i y, b a false = opening i y ∧ V i y = true := by
    apply output_iff.mp
    have ne := (legal a).2.2.1
    rw [zero] at ne
    exact Bool.eq_true_of_not_eq_false ne
  choose i y he hv using op
  let f (a : Fin l) : ↥(sat V) :=
    ⟨i a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,y a,hv a⟩⟩
  have neq (a c : Fin l) (lt : a < c) (eq : f a = f c) : False := by
    have e : i a = i c := congrArg Subtype.val eq
    have ha := he a
    rw [e] at ha
    have h := (before a c lt).2 false false
    rw [ha,he c] at h
    have gt := Nat.lt_trans (legal a).1 (before a c lt).1
    rw [ha,he c,rigid h] at gt
    exact Nat.lt_irrefl _ gt
  have inj : Function.Injective f := by
    intro a c heq
    rcases lt_trichotomy a c with lt|eq|gt
    · exact (neq a c lt heq).elim
    · exact eq
    · exact (neq c a gt heq.symm).elim
  simpa using Fintype.card_le_of_injective f inj

private def segment (i : Fin k) (y : Transcript n) : Block (width k n) :=
  fun b => if b then closing n i else opening i y

private theorem legal {i : Fin k} {y : Transcript n} (yes : V i y = true) :
    LegalBlock (empty _) (output V) (topSystem _) (segment i y) := by
  have comp : Compatible (empty _) (opening i y) (closing n i) := by
    intro t ht _
    simp only [opening] at ht
    simp only [closing,decide_eq_true_eq]
    split at ht
    next e => exact e.le
    next => exact le_of_lt (of_decide_eq_true ht)
  have op := (output_iff (V := V) (x := opening i y)).mpr ⟨i,y,rfl,yes⟩
  have ne : opening i y ≠ closing n i := by
    intro e
    rw [e,closed] at op
    contradiction
  refine ⟨compatible_binary_lt comp ne,comp,?_,?_,fun _ _ _ _ => trivial⟩
  · simp [segment,op,zero]
  · simp [segment,closed,zero]

private theorem before {i j : Fin k} (lt : i < j) (y z : Transcript n) :
    BlocksBefore (empty _) (segment i y) (segment j z) := by
  have comp (a b : Bool) : Compatible (empty _) (segment i y a) (segment j z b) := by
    intro t ht _
    let r := (finProdFinEquiv.symm t).1
    have le : r ≤ i := by
      cases a
      · change opening i y t = true at ht
        unfold opening at ht
        dsimp only at ht
        split at ht
        next e => exact e.le
        next => exact le_of_lt (of_decide_eq_true ht)
      · exact of_decide_eq_true ht
    have hj : (finProdFinEquiv.symm t).1 < j := lt_of_le_of_lt le lt
    cases b
    · change opening j z t = true
      simp only [opening,ite_eq_right hj.ne,decide_eq_true hj]
    · exact decide_eq_true hj.le
  refine ⟨compatible_binary_lt (comp true false) ?_,comp⟩
  change closing n i ≠ opening j z
  intro e
  have h := enter j z
  rw [← e] at h
  simp [closing,wire,not_le.mpr lt] at h

theorem lower (V : Tests k n) :
    IndependentBlocks (empty _) (output V) (topSystem _) (sat V).card := by
  let idx := (sat V).orderIsoOfFin rfl
  have good (i : Fin (sat V).card) : ∃ y, V (idx i).val y = true :=
    (Finset.mem_filter.mp (idx i).property).2
  choose y hy using good
  refine ⟨fun i => segment (idx i).val (y i),fun i => legal (hy i),?_⟩
  exact fun i j h => before (idx.strictMono h) _ _

theorem rank (V : Tests k n) :
    IsRank (empty (width k n)) (output V) (topSystem _) (2 * (sat V).card) := by
  have ht : Respects (empty (width k n)) (topSystem _) := fun _ _ _ _ _ => trivial
  obtain ⟨r,hr⟩ := rank_exists _ (output V) _ ht
  obtain ⟨s,hs,he⟩ := block_number_exact ht hr
  have h : s = (sat V).card := Nat.le_antisymm (upper hs.1) (hs.2 _ (lower V))
  rw [h,zero,top] at he
  simpa [he] using hr

end NPOracle.KrentelLayers
