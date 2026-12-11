import Theoretical.Hierarchy.Advice.PublicProofCorrect
import Theoretical.Hierarchy.Advice.AdviceTests

namespace NPOracle.TodaExistential.Timed

open BitEmit BitOracleTime SATQueryCertificate RawSATBatch AdaptiveSATBlocks

namespace ShiftBatch

variable (P : AdviceTable) (B : ShiftBatch)

open Polynomial

variable {B}

theorem permitted_bound (clock : B.Clocked) : ∃ cap : Polynomial Nat, B.permitted cap.eval := by
  obtain ⟨hf,hs,hk,hq,-⟩ := clock
  obtain ⟨f,fle⟩ := unary_bound hf
  obtain ⟨g,gle⟩ := unary_bound hs
  obtain ⟨k,kle⟩ := unary_bound hk
  obtain ⟨p,ple⟩ := hq.length.bound
  let r := k + 1 + (2*X + 1 + (2*f + 1 + g))
  refine ⟨p.comp r,fun w x y i => ?_⟩
  let z : Rows B.num := ⟨⟨w,x,y⟩,i⟩
  change _ ≤ (p.comp r).eval w.length
  rw [eval_comp]
  refine (ple z).trans (nat_polynomial_eval_monotone p ?_)
  have h1 := fle w.length
  have h2 := gle w.length
  have h3 := i.isLt.trans_le (kle w.length)
  simp only [rowInput,request,z,frame,ThresholdEncoding.unary_length,List.length_append,
    List.length_ofFn,r,eval_add,eval_X,eval_one,eval_mul,eval_ofNat]
  omega

variable {A : Type} {s w : A → List Bool}

theorem certified_writer (clock : B.Clocked) (m : A → Nat) (hm : Counts s m)
    (a : ∀ i, P.RowsAt (m i)) (ha : Writes s (fun i => List.ofFn (a i))) (hw : Writes s w)
    (x : ∀ i, Transcript (B.first (w i).length)) (hx : Writes s (fun i => List.ofFn (x i)))
    (y : ∀ i, Transcript (B.second (w i).length)) (hy : Writes s (fun i => List.ofFn (y i)))
    (r : ∀ i, Transcript (B.count (w i).length)) (hr : Writes s (fun i => List.ofFn (r i)))
    (z : ∀ i, Transcript (B.count (w i).length * P.proofSize.eval (m i)))
    (hz : Writes s (fun i => List.ofFn (z i))) :
    Tests s (fun i => certified P B (m i) (a i) (w i) (x i) (y i) (r i) (z i)) := by
  let k := fun i => B.count (w i).length
  let arg := fun j : Rows k => (⟨⟨w j.1,x j.1,y j.1⟩,j.2⟩ : Rows B.num)
  have col := Counts.column s k
  have req := hw.pair (hx.pair hy)
  have query := clock.2.2.2.1.pull arg (col.unary.append (req.row k))
  have bit := Tests.digit (f := fun j : Rows k => r j.1) (hr.row k) (fun j => j.2) col
  have proof := Writes.subrow (m := fun j : Rows k => k j.1) ((hm.eval P.proofSize).row k)
    (bits := fun j => z j.1) (hz.row k) (fun j => j.2) col
  exact Tests.allBits (clock.2.2.1.pull w hw)
    (fun i j => P.check (m i) (a i) (B.ask (w i) (x i) (y i) j) (r i j) (readTable (z i) j))
    (P.check_writer (hm.row k) (fun j => a j.1) (ha.row k) query bit _ proof)

theorem simulate_writer (clock : B.Clocked) (p : Polynomial Nat) (b : Bool)
    (u : ∀ i, Transcript (firstBits P B p.eval (w i).length))
    (v : ∀ i, Transcript (lastBits P B p.eval (w i).length))
    (hw : Writes s w) (hu : Writes s (fun i => List.ofFn (u i)))
    (hv : Writes s (fun i => List.ofFn (v i))) :
    Tests s (fun i => simulate P B p.eval b (w i) (u i) (v i)) := by
  let k := fun i => B.count (w i).length
  let m := fun i => p.eval (w i).length
  let l := fun i => k i * P.proofSize.eval (m i)
  let left := fun i => readPair (m := B.first (w i).length) (n := P.length (m i)) (u i)
  let right := fun i => readPair (m := B.second (w i).length) (n := k i + l i) (v i)
  let data := fun i => readPair (m := k i) (n := l i) (right i).2
  obtain ⟨hx,ha⟩ := Writes.blocks (n := fun i => P.length (m i))
    (bits := u) (clock.1.pull w hw) hu
  obtain ⟨hy,hrest⟩ := Writes.blocks (n := fun i => k i + l i)
    (bits := v) (clock.2.1.pull w hw) hv
  obtain ⟨hr,hz⟩ := Writes.blocks (n := l) (bits := fun i => (right i).2)
    (clock.2.2.1.pull w hw) hrest
  have check := certified_writer P clock m (hw.length.eval p) (fun i => (left i).2) ha hw
    (fun i => (left i).1) hx (fun i => (right i).1) hy (fun i => (data i).1) hr
    (fun i => (data i).2) hz
  have finish := Writes.pull clock.2.2.2.2 (fun i => (⟨w i,b,(data i).1⟩ : B.Output))
    (hw.pair ((Writes.fixed s [b]).append hr))
  exact check.not.or finish

end ShiftBatch

end NPOracle.TodaExistential.Timed
