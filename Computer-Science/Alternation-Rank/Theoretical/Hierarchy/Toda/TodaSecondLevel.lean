import Theoretical.Hierarchy.Toda.TodaSecondLevelModel
import Theoretical.Machines.BitOracle.BitOracleObserve
import Theoretical.Hierarchy.Toda.TodaProjection
import Theoretical.Hierarchy.Toda.TodaH1

namespace NPOracle

open BitEmit BitOracleTime BitQuerySubstitution TodaExistential.Timed SATQueryCertificate
  RawSATBatch Polynomial

/-- The input family may include a fixed number of auxiliary strings.
Only the length of the original instance is charged to the time bound. -/
theorem BitEmit.Writes.thenOracle {A : Type} {s f z : A → List Bool} {n : A → Nat}
    (h : Writes s f) {M : Machine} {O : List Bool → Bool} (input time : Polynomial Nat)
    (size : ∀ a, (s a).length = input.eval (n a))
    (run : ∀ a, Returns M O (f a) (z a) (time.eval (n a))) :
    ∃ (B : Machine) (clock : Polynomial Nat), ∀ a, Returns B O (s a) (z a) (clock.eval (n a)) := by
  obtain ⟨bound,hb⟩ := h.length.bound
  obtain ⟨G,hG⟩ := h
  refine ⟨front G M,G.clock.comp input + time + 2 * bound.comp input + 4,fun a => ?_⟩
  refine ((run a).front G (hG a)).weaken ?_
  have ha := hb a
  simp only [eval_add,eval_comp,eval_mul,eval_ofNat,← size]
  omega

theorem TodaExistential.Timed.deterministic_sat_ph {L : List Bool → Prop} {A : Machine}
    (clock : Polynomial Nat)
    (run : ∀ w, Returns A answerBit (frame w []) [characteristic L w] (clock.eval w.length)) :
    InPH L := by
  apply sat_bpp_in_ph
  refine ⟨A,0,clock,fun w => ⟨fun _ => characteristic L w,fun t => ?_,?_⟩⟩
  · have empty : List.ofFn t = [] := List.eq_nil_of_length_eq_zero (by simp)
    unfold beforeInput
    rw [empty]
    exact run w
  · simp [eventCount]

namespace TodaExistential.Timed

open BitOracleReplay

variable {L K : List Bool → Prop}

theorem pnp_sat (h : InPNP K) :
    ∃ (A : Machine) (p : Polynomial Nat),
      ∀ u, Returns A answerBit u [characteristic K u] (p.eval u.length) := by
  obtain ⟨O,hO,M,t,run⟩ := h
  obtain ⟨A,p,work⟩ := replace_deterministic hO run
  exact ⟨A,p,work⟩

theorem pnp_ph (h : InPNP K) : InPH K := by
  obtain ⟨M,p,run⟩ := pnp_sat h
  let s := fun w => frame w []
  have hw : Writes s id :=
    (read_frame (s := s) (w := id) (r := fun _ => []) (Writes.input s)).1
  have len (w : List Bool) : (s w).length = (X + 1 + X : Polynomial Nat).eval w.length := by
    simp only [s,frame,List.append_nil,List.length_append,ThresholdEncoding.unary_length,eval_add,
      eval_X,eval_one]
  obtain ⟨A,t,works⟩ := hw.thenOracle (n := List.length)
    (z := fun w => [characteristic K w]) _ _ len run
  exact deterministic_sat_ph t works

theorem neg_bit (L : List Bool → Prop) (w : List Bool) :
    characteristic (fun u => ¬L u) w = !characteristic L w := by
  apply Bool.eq_iff_iff.mpr
  simp [characteristic]

theorem pnp_neg (h : InPNP K) : InPNP (fun u => ¬ K u) := by
  obtain ⟨A,p,run⟩ := pnp_sat h
  let f := fun (v : Option Bool) => !(v.getD false)
  refine ⟨_,sat_in_np,observe A f,p+1,fun u => ?_⟩
  change Returns (observe A f) answerBit u [characteristic (fun x => ¬K x) u] ((p+1).eval u.length)
  rw [neg_bit,eval_add,eval_one]
  exact (run u).observe f

theorem sigma_two_ph (h : InSigmaTwo L) : InPH L := by
  obtain ⟨K,hK,p,eq⟩ := h
  exact (funext fun w => propext (eq w)).symm ▸ ph_exists p (pnp_ph hK)

theorem pi_two_ph (h : InPiTwo L) : InPH L := by
  obtain ⟨K,hK,p,eq⟩ := h
  have e : L = fun w => ∀ t : Transcript (p.eval w.length), ¬ K (frame w (List.ofFn t)) := by
    funext w
    apply propext
    rw [← not_exists,← eq,not_not]
  rw [e]
  exact ph_forall p (pnp_ph (pnp_neg hK))

theorem bpp_neg (h : BPPWithSAT L) : BPPWithSAT (fun u => ¬ L u) := by
  obtain ⟨M,p,t,works⟩ := h
  let f := fun (v : Option Bool) => !(v.getD false)
  refine ⟨observe M f,p,t+1,fun w => ?_⟩
  obtain ⟨out,run,err⟩ := works w
  refine ⟨fun r => !(out r),fun r => ?_,?_⟩
  · have h : Returns M answerBit (beforeInput w r) [out r] (t.eval w.length) := run r
    rw [eval_add,eval_one]
    exact h.observe f
  · refine (Nat.mul_le_mul_left _ (eventCount_mono ?_)).trans err
    intro r h hr
    exact h ((congrArg Bool.not hr).trans (neg_bit L w).symm)

end TodaExistential.Timed

end NPOracle
