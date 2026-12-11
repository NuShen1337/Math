import Theoretical.Hierarchy.Advice.PrefixZeroErrorModel
import Theoretical.Machines.BitOracle.BitWriterIndex
import Theoretical.Hierarchy.Advice.PrefixSearch

namespace NPOracle.PrefixSearch.Extension

open ThresholdEncoding SATQueryCertificate BitEmit BitOracleTime

def lead (s : List Bool) := (indexOnes.apply false s).length
def strip (s : List Bool) := s.drop (lead s + 1)
def left (s : List Bool) := (strip s).take (lead s)
def right (s : List Bool) := (strip s).drop (lead s)

theorem lead_eq (n : Nat) (s : List Bool) : lead (unary n ++ s) = n := by
  rw [lead,first_ones,List.length_replicate]

theorem strip_eq (n : Nat) (s : List Bool) : strip (unary n ++ s) = s := by
  rw [strip,lead_eq,← unary_length,List.drop_append_length]

theorem left_eq (w r : List Bool) : left (frame w r) = w := by
  rw [left,frame,List.append_assoc,strip_eq,lead_eq,List.take_left]

theorem right_eq (w r : List Bool) : right (frame w r) = r := by
  rw [right,frame,List.append_assoc,strip_eq,lead_eq,List.drop_append_length]

theorem decompose (s : List Bool) (h : lead s < s.length) :
    s = unary (lead s) ++ strip s := by
  induction s with
  | nil => simp at h
  | cons b s ih =>
    cases b with
    | false =>
      have e : lead (false :: s) = 0 := lead_eq 0 s
      rw [strip,e]
      rfl
    | true =>
      have e : lead (true :: s) = lead s + 1 := rfl
      rw [e,List.length_cons] at h
      rw [strip,e]
      exact congrArg (List.cons true) (ih (Nat.lt_of_succ_lt_succ h))

variable (R : Task)

def good (q t : List Bool) : Prop :=
  lead q + 1 + lead q ≤ q.length ∧ lead (right q) < (right q).length ∧
  (right q).length = R.width (left q) ∧ lead (right q) ≤ t.length

instance (q t : List Bool) : Decidable (good R q t) := by unfold good; infer_instance

def candidate (q t : List Bool) := (t.take (lead (right q))) ++ false :: strip (right q)

/-- The fallback certificate guesses the wrong answer on the empty
input. This requires only one constant bit of the language. -/
def fallback (b : Bool) := (!b) :: List.replicate (R.witness.eval 0) false

def pair (b : Bool) (u : List Bool) : List Bool × List Bool :=
  let q := left u
  let t := right u
  if good R q t then (left q,candidate q t) else ([],fallback R b)

theorem parse {q t : List Bool} (h : good R q t) :
    q = Task.request (left q) (lead (right q)) (strip (right q)) ∧
    lead (right q) + 1 + (strip (right q)).length = R.width (left q) := by
  obtain ⟨hlen,hk,hw,_⟩ := h
  have ln : (left q).length = lead q := by
    simp only [left,strip,List.length_take,List.length_drop]
    omega
  have qr : q = frame (left q) (right q) := by
    rw [frame,ln,List.append_assoc,left,right,List.take_append_drop]
    exact decompose q (by omega)
  refine ⟨qr.trans (congrArg (frame (left q)) (decompose _ hk)),?_⟩
  rw [strip,List.length_drop]
  omega

theorem pair_valid (b : Bool) (u : List Bool) :
    (pair R b u).2.length = R.width (pair R b u).1 ∧ (pair R b u).1.length ≤ u.length := by
  simp only [pair]
  split
  · rename_i h
    have hn := (parse R h).2
    have ht := h.2.2.2
    constructor
    · dsimp only
      rw [candidate,List.length_append,List.length_take,min_eq_left ht,List.length_cons]
      omega
    · simp only [left,strip,List.length_take,List.length_drop]
      omega
  · simp [fallback,Task.width]

def test (b : Bool) (u : List Bool) := R.check (pair R b u).1 (pair R b u).2 = true

private theorem word {n : Nat} (s : List Bool) (h : s.length = n) :
    ∃ t : Transcript n, List.ofFn t = s := by
  subst n
  exact ⟨s.get,List.ofFn_get s⟩

theorem extension_iff {L : List Bool → Prop} (hd : R.Defines L) (q : List Bool) :
    R.extendible q ↔ ∃ t : Transcript q.length, test R (characteristic L []) (frame q (List.ofFn t)) := by
  constructor
  · rintro ⟨w,k,s,rfl,len,f,hf,hyes⟩
    let q := Task.request w k s
    have size : q.length = w.length + 1 + w.length + (k + 1 + s.length) := by
      simp only [q,Task.request,frame,List.length_append,unary_length]
    obtain ⟨t,ht⟩ := word (n := q.length) (f ++ List.replicate (q.length - k) false)
      (by rw [List.length_append,List.length_replicate,hf]; omega)
    have goodQ : good R q (List.ofFn t) := by
      unfold good
      rw [List.length_ofFn,size]
      simp only [q,Task.request,left_eq,right_eq,lead_eq,List.length_append,unary_length]
      rw [frame,List.append_assoc,lead_eq]
      omega
    refine ⟨t,?_⟩
    change test R _ (frame q (List.ofFn t))
    simp only [test,pair,left_eq,right_eq,ite_eq_left goodQ]
    rw [ht]
    simp only [candidate,q,Task.request,left_eq,right_eq,lead_eq,strip_eq]
    rw [← hf,List.take_left]
    exact hyes
  · rintro ⟨t,h⟩
    simp only [test,pair,left_eq,right_eq] at h
    split at h
    · rename_i ok
      obtain ⟨eq,sz⟩ := parse R ok
      exact ⟨_,_,_,eq,sz,_,(List.length_take ..).trans (min_eq_left ok.2.2.2),h⟩
    · have bad := (hd []).2 (fallback R (characteristic L [])) (by simp [fallback,Task.width]) h
      simp [fallback] at bad

end NPOracle.PrefixSearch.Extension
