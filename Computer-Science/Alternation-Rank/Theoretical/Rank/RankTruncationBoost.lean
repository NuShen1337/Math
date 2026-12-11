import Theoretical.Machines.BitOracle.BitOracleTripleCount
import Theoretical.Hierarchy.Toda.TodaBatchModel

namespace NPOracle.RankTruncation

open BatchAdvice

open Polynomial BitOracleRepeat BitOracleTime RawSATBatch TodaExistential.Timed

private theorem step1 (a n e : Nat) (ha : 12*a ≤ 5*n)
    (eq : e + 2*a^3 = 3*a^2*n) : 13*e ≤ 5*n^3 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ha
  have bound : (13*3*25)*a^2*(5*n) ≤ 5*(5*n)^3 + (13*2*125)*a^3 := by
    rw [hd]
    ring_nf
    omega
  ring_nf at bound eq ⊢
  omega

private theorem step2 (a n e : Nat) (ha : 13*a ≤ 5*n)
    (eq : e + 2*a^3 = 3*a^2*n) : 3*e ≤ n^3 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ha
  have bound : (3*3*25)*a^2*(5*n) ≤ (5*n)^3 + (3*2*125)*a^3 := by
    rw [hd]
    ring_nf
    omega
  ring_nf at bound eq ⊢
  omega

theorem triple (A : PolynomialSATBatchDecision) (O : List Bool → Bool) (L : List Bool → Prop)
    {u v s t : Nat}
    (improve : ∀ a n e : Nat, u*a ≤ v*n → e + 2*a^3 = 3*a^2*n → s*e ≤ t*n^3)
    (err : ∀ w, u * eventCount (Transcript (A.coins.eval w.length))
      (fun tape => A.output O w tape ≠ characteristic L w) ≤
        v * Fintype.card (Transcript (A.coins.eval w.length))) :
    ∃ B : PolynomialSATBatchDecision, B.coins = C 3 * A.coins ∧
      B.time = clock A.machine A.coins (C 3) A.time ∧
      ∀ w, s * eventCount (Transcript (B.coins.eval w.length))
        (fun tape => B.output O w tape ≠ characteristic L w) ≤
          t * Fintype.card (Transcript (B.coins.eval w.length)) := by
  let r : Polynomial Nat := C 3
  let R := machine A.machine A.coins r
  let time := clock A.machine A.coins r A.time
  have packed (w : List Bool) :
      let n := w.length
      let size := (r*A.coins).eval n
      ∃ (qs : Transcript size → List (List Bool)) (out : (List Bool → Bool) → Transcript size → Bool),
        (∀ D tape, Reports R D (beforeInput w tape) (time.eval n) (qs tape) (out D tape)) ∧
        s * eventCount (Transcript size) (fun tape => out O tape ≠ characteristic L w) ≤
          t * Fintype.card (Transcript size) := by
    dsimp only
    rw [eval_mul]
    refine ⟨fun tape => (List.finRange (r.eval w.length)).flatMap fun i =>
      A.batch w (splitTapes tape i),fun D tape => majorityVote (A.output D w) (splitTapes tape),?_,?_⟩
    · intro D tape
      exact run_tape_trace A.machine A.coins r D A.time w (A.output D w) (A.batch w) (A.runs D w) tape
    · unfold r
      rw [eval_C]
      let e := splitTapes (copies := 3) (coins := A.coins.eval w.length)
      let bad := fun ts : Fin 3 → Transcript (A.coins.eval w.length) =>
        majorityVote (A.output O w) ts ≠ characteristic L w
      have same : eventCount _ (fun tape => bad (e tape)) = eventCount _ bad := by
        rw [eventCount_card,eventCount_card,Nat.card_congr (e.subtypeEquivOfSubtype (p := bad))]
      change s * eventCount _ (fun tape => bad (e tape)) ≤ t * Fintype.card (Transcript (3*A.coins.eval w.length))
      rw [same,Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin]
      exact improve _ _ _ (err w) (three_votes_eq _ _)
  dsimp only at packed
  choose qs out run correct using packed
  exact ⟨⟨R,r*A.coins,time,qs,fun D w => out w D,fun D w => run w D⟩,rfl,rfl,correct⟩

/-- Two layers of three disjoint copies use nine original batches.
The full trace is fixed independently of every oracle response. -/
theorem boost (A : PolynomialSATBatchDecision) (O L : List Bool → Prop) (np : InNP O)
    (err : ∀ w, 12 * eventCount (Transcript (A.coins.eval w.length))
      (fun tape => A.output (characteristic O) w tape ≠ characteristic L w) ≤
        5 * Fintype.card (Transcript (A.coins.eval w.length))) : InBPPNPBatch L := by
  obtain ⟨B,_,_,next⟩ := triple A (characteristic O) L step1 err
  have last : ∀ a n e : Nat, 13*a ≤ 5*n → e + 2*a^3 = 3*a^2*n → 3*e ≤ 1*n^3 := by
    simpa only [one_mul] using step2
  obtain ⟨D,_,_,done⟩ := triple B (characteristic O) L last next
  exact ⟨O,np,D,by simpa only [one_mul] using done⟩

end NPOracle.RankTruncation
