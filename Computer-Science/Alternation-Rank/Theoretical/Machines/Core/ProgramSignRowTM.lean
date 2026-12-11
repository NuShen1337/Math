import Theoretical.Machines.Core.ProgramSignRowTMModel
import Theoretical.Rank.RankHeaderTM

namespace NPOracle.ProgramSignRowTM

open Turing StateTransition

private abbrev step := TM2.step instructions
private abbrev Runs (a b : Cfg) (n : Nat) := Nonempty (EvalsToInTime step a (some b) n)

private theorem one {a b : Cfg} (h : step a = some b) : Runs a b 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩

private theorem follow {a b c : Cfg} {m n : Nat} (h : Runs a b m) (g : Runs b c n) : Runs a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step m n a b (some c) h g⟩

local macro "row_step" : tactic =>
  `(tactic| simp [step,TM2.step,TM2.stepAux,instructions,paired,store,jump,seed,config,ready,bank,
      Function.update,Option.isSome,Option.getD] <;>
    congr <;> funext k <;> cases k <;> first | rfl | rename_i b; cases b <;> rfl)

private theorem arity_bit (t : Tapes) (p n : Bool) :
    step (ready (.scan true) {
      t with
      arity := ()::t.arity
      positivePlane := p::t.positivePlane
      negativePlane := n::t.negativePlane}) = some (ready (.scan true) {
        t with
        usedPrefix := ()::t.usedPrefix
        positiveBackward := p::t.positiveBackward
        negativeBackward := n::t.negativeBackward
        left := false::t.left
        right := false::t.right
        index := ()::t.index}) := by row_step

private theorem arity_nil (t : Tapes) :
    step (ready (.scan true) {t with arity := []}) = some (ready (.scan false) {t with arity := []}) := by row_step

private theorem padding_bit (t : Tapes) (p n : Bool) :
    step (ready (.scan false) {
      t with
      padding := ()::t.padding
      positivePlane := p::t.positivePlane
      negativePlane := n::t.negativePlane}) =
      some (ready (.scan false) {t with usedPadding := ()::t.usedPadding}) := by row_step

private theorem padding_nil (t : Tapes) :
    step (ready (.scan false) {t with padding := []}) = some (ready .restorePrefix {t with padding := []}) := by row_step

private theorem restore_bit (t : Tapes) (p n : Bool) :
    step (ready .restorePrefix {
      t with
      usedPrefix := ()::t.usedPrefix
      positiveBackward := p::t.positiveBackward
      negativeBackward := n::t.negativeBackward}) = some (ready .restorePrefix {
        t with
        arity := ()::t.arity
        positiveRow := p::t.positiveRow
        negativeRow := n::t.negativeRow}) := by row_step

private theorem restore_nil (t : Tapes) :
    step (ready .restorePrefix {t with usedPrefix := []}) = some (ready .restorePadding {t with usedPrefix := []}) := by row_step

private theorem tail_bit (t : Tapes) :
    step (ready .restorePadding {t with usedPadding := ()::t.usedPadding}) =
      some (ready .restorePadding {t with padding := ()::t.padding}) := by row_step

private theorem tail_nil (t : Tapes) :
    step (ready .restorePadding {t with usedPadding := []}) =
      some (config none {okay := true} {t with usedPadding := []}) := by row_step

private theorem push_replicate {A : Type} (x : A) (n : Nat) (acc : List A) :
    List.replicate n x ++ x :: acc = List.replicate (n+1) x ++ acc := by
  rw [List.replicate_succ',List.append_assoc]
  rfl

private theorem scan_arity (t : Tapes) (p n : List Bool) (same : p.length = n.length) :
    Runs (ready (.scan true) {
        t with
        arity := List.replicate p.length ()
        positivePlane := p ++ t.positivePlane
        negativePlane := n ++ t.negativePlane })
      (ready (.scan false) {
        t with
        arity := []
        usedPrefix := List.replicate p.length () ++ t.usedPrefix
        positiveBackward := p.reverse ++ t.positiveBackward
        negativeBackward := n.reverse ++ t.negativeBackward
        left := List.replicate p.length false ++ t.left
        right := List.replicate p.length false ++ t.right
        index := List.replicate p.length () ++ t.index }) (p.length+1) := by
  induction p generalizing t n with
  | nil =>
    have e : n = [] := List.length_eq_zero_iff.mp (by simpa using same.symm)
    subst n
    exact one (arity_nil t)
  | cons p ps ih =>
    obtain _ | ⟨n,ns⟩ := n
    · simp at same
    · simp only [List.length_cons,Nat.add_right_cancel_iff] at same
      have h := one (arity_bit {
        t with
        arity := List.replicate ps.length ()
        positivePlane := ps ++ t.positivePlane
        negativePlane := ns ++ t.negativePlane} p n)
      have next := ih {
        t with
        usedPrefix := ()::t.usedPrefix
        positiveBackward := p::t.positiveBackward
        negativeBackward := n::t.negativeBackward
        left := false::t.left
        right := false::t.right
        index := ()::t.index} ns same
      simpa only [List.length_cons,List.replicate_succ,List.reverse_cons,List.append_assoc,List.cons_append,
        List.singleton_append,List.nil_append,push_replicate,Nat.add_comm 1 (ps.length+1)] using follow h next

private theorem scan_padding (t : Tapes) (p n : List Bool) (same : p.length = n.length) :
    Runs (ready (.scan false) {
        t with
        padding := List.replicate p.length ()
        positivePlane := p ++ t.positivePlane
        negativePlane := n ++ t.negativePlane })
      (ready .restorePrefix {t with padding := [], usedPadding := List.replicate p.length () ++ t.usedPadding}) (p.length+1) := by
  induction p generalizing t n with
  | nil =>
    have e : n = [] := List.length_eq_zero_iff.mp (by simpa using same.symm)
    subst n
    exact one (padding_nil t)
  | cons p ps ih =>
    obtain _ | ⟨n,ns⟩ := n
    · simp at same
    · simp only [List.length_cons,Nat.add_right_cancel_iff] at same
      have h := one (padding_bit {
        t with
        padding := List.replicate ps.length ()
        positivePlane := ps ++ t.positivePlane
        negativePlane := ns ++ t.negativePlane} p n)
      have next := ih {t with usedPadding := ()::t.usedPadding} ns same
      simpa only [List.length_cons,List.replicate_succ,List.cons_append,push_replicate,
        Nat.add_comm 1 (ps.length+1)] using follow h next

private theorem restore_rows (t : Tapes) (p n : List Bool) (same : p.length = n.length) :
    Runs (ready .restorePrefix {
        t with
        usedPrefix := List.replicate p.length ()
        positiveBackward := p
        negativeBackward := n})
      (ready .restorePadding {
        t with
        usedPrefix := []
        positiveBackward := []
        negativeBackward := []
        arity := List.replicate p.length () ++ t.arity
        positiveRow := p.reverse ++ t.positiveRow
        negativeRow := n.reverse ++ t.negativeRow}) (p.length+1) := by
  induction p generalizing t n with
  | nil =>
    have e : n = [] := List.length_eq_zero_iff.mp (by simpa using same.symm)
    subst n
    exact one (restore_nil {t with positiveBackward := [], negativeBackward := []})
  | cons p ps ih =>
    obtain _ | ⟨n,ns⟩ := n
    · simp at same
    · simp only [List.length_cons,Nat.add_right_cancel_iff] at same
      have h := one (restore_bit {
        t with
        usedPrefix := List.replicate ps.length ()
        positiveBackward := ps
        negativeBackward := ns} p n)
      have next := ih {
        t with
        arity := ()::t.arity
        positiveRow := p::t.positiveRow
        negativeRow := n::t.negativeRow} ns same
      simpa only [List.length_cons,List.replicate_succ,List.reverse_cons,List.append_assoc,List.singleton_append,
        push_replicate,Nat.add_comm 1 (ps.length+1)] using follow h next

private theorem restore_tail (t : Tapes) (n : Nat) :
    Runs (ready .restorePadding {t with usedPadding := List.replicate n ()})
      (config none {okay := true} {t with usedPadding := [], padding := List.replicate n () ++ t.padding}) (n+1) := by
  induction n generalizing t with
  | zero => exact one (tail_nil t)
  | succ n ih =>
    have first := one (tail_bit {t with usedPadding := List.replicate n ()})
    have next := ih {t with padding := ()::t.padding}
    simpa only [List.replicate_succ,push_replicate,Nat.add_comm 1 (n+1)] using follow first next

/-- Consume one row of both sign planes. The lower-triangular positions
are copied in order, padding is consumed, and both unary counters are
restored. The same pass prepares the two zero histories and unary field
index for the physical single-field verifier. -/
theorem run_row (p n padP padN tailP tailN : List Bool) (same : p.length = n.length)
    (pad : padP.length = padN.length) :
    Nonempty (EvalsToInTime machine.step (start p.length padP.length (p++padP++tailP) (n++padN++tailN))
      (some (final p.length padP.length tailP tailN p n)) (timeBound p.length padP.length)) := by
  let captured : Tapes := {
    positiveBackward := p.reverse
    negativeBackward := n.reverse
    usedPrefix := List.replicate p.length ()
    left := List.replicate p.length false
    right := List.replicate p.length false
    index := List.replicate p.length () }
  have scan := scan_arity {
    positivePlane := padP++tailP
    negativePlane := padN++tailN
    padding := List.replicate padP.length ()} p n same
  have padRun := scan_padding {captured with positivePlane := tailP, negativePlane := tailN} padP padN pad
  have backRun := restore_rows {
    captured with
    positivePlane := tailP
    negativePlane := tailN
    usedPadding := List.replicate padP.length ()} p.reverse n.reverse (by simpa using same)
  have stop := restore_tail {
    captured with
    positivePlane := tailP
    negativePlane := tailN
    positiveBackward := []
    negativeBackward := []
    arity := List.replicate p.length ()
    usedPrefix := []
    positiveRow := p
    negativeRow := n} padP.length
  dsimp only [captured] at padRun backRun stop
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at scan padRun backRun stop
  have run := follow (follow (follow scan padRun) backRun) stop
  have clock : p.length+1+(padP.length+1)+(p.length+1)+(padP.length+1) = timeBound p.length padP.length := by
    unfold timeBound
    omega
  change Runs _ _ _
  simpa only [clock,start,final,List.append_assoc] using run

private theorem plate_prefix {n : Nat} (i : Fin n) (plane : List Bool) (h : plane.length = n*n) :
    (plane.drop (i.val*n)).take i.val = List.ofFn (ThresholdEncoding.readSign n plane i) := by
  have rowEnd : i.val*n+i.val ≤ plane.length := by
    rw [h]
    calc
      i.val*n+i.val ≤ (i.val+1)*n := by
        rw [Nat.add_mul,Nat.one_mul]
        exact Nat.add_le_add_left i.isLt.le _
      _ ≤ n*n := Nat.mul_le_mul_right n i.isLt
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_take_of_le]
    rw [List.length_drop]
    omega
  · intro j hj hj'
    rw [List.getElem_take,List.getElem_drop,List.getElem_ofFn]
    unfold ThresholdEncoding.readSign ThresholdEncoding.readTable
    simp only [finProdFinEquiv_apply_val,List.getD_eq_getElem?_getD]
    have eq : j+n*i.val = i.val*n+j := by ac_rfl
    simp [eq,List.getElem?_eq_getElem (show i.val*n+j < plane.length from by
      have : j < i.val := by simpa only [List.length_ofFn] using hj'
      omega)]

private theorem split_plate {n : Nat} (i : Fin n) (plane : List Bool) (h : plane.length = n*n) :
    let pad := (plane.drop (i.val*n+i.val)).take (n-i.val)
    let rows := plane.drop ((i.val+1)*n)
    pad.length = n-i.val ∧
      List.ofFn (ThresholdEncoding.readSign n plane i) ++ pad ++ rows = plane.drop (i.val*n) := by
  have fit : (i.val+1)*n ≤ n*n := Nat.mul_le_mul_right n i.isLt
  rw [Nat.add_mul,Nat.one_mul] at fit
  have finish : i.val*n+i.val+(n-i.val) = (i.val+1)*n := by
    rw [Nat.add_mul,Nat.one_mul]
    have := i.isLt
    omega
  dsimp only
  constructor
  · apply List.length_take_of_le
    rw [List.length_drop,h]
    have := i.isLt
    omega
  · have leftDrop : (plane.drop (i.val*n)).drop i.val = plane.drop (i.val*n+i.val) := by
      rw [List.drop_drop]
    have lastDrop : ((plane.drop (i.val*n)).drop i.val).drop (n-i.val) = plane.drop ((i.val+1)*n) := by
      rw [leftDrop,List.drop_drop,finish]
    rw [← plate_prefix i plane h,List.append_assoc,← leftDrop,← lastDrop,List.take_append_drop,List.take_append_drop]

/-- Physically expose the exact positive and negative signs decoded from
the two raw row-major planes. All bits through the current row, including
padding on and above the diagonal, are consumed. -/
theorem run_signed_row {n : Nat} (i : Fin n) (S : CertificateVerifier.Signs n) (positive negative : List Bool)
    (hp : positive.length = n*n) (hn : negative.length = n*n)
    (hSigns : ThresholdEncoding.readSigns n (positive++negative) = S) :
    Nonempty (EvalsToInTime machine.step
      (start i.val (n-i.val) (positive.drop (i.val*n)) (negative.drop (i.val*n)))
      (some (final i.val (n-i.val) (positive.drop ((i.val+1)*n)) (negative.drop ((i.val+1)*n))
        (List.ofFn (S.positive i)) (List.ofFn (S.negative i)))) (2*n+4)) := by
  have p : S.positive = ThresholdEncoding.readSign n positive := by
    rw [← hSigns,ThresholdEncoding.readSigns,RankHeaderTM.read_sign_append _ _ hp]
  have q : S.negative = ThresholdEncoding.readSign n negative := by
    rw [← hSigns,ThresholdEncoding.readSigns,← hp,List.drop_append_length]
  obtain ⟨sepP,sourceP⟩ := split_plate i positive hp
  obtain ⟨sepN,sourceN⟩ := split_plate i negative hn
  have copy := run_row (List.ofFn (ThresholdEncoding.readSign n positive i))
    (List.ofFn (ThresholdEncoding.readSign n negative i))
    ((positive.drop (i.val*n+i.val)).take (n-i.val)) ((negative.drop (i.val*n+i.val)).take (n-i.val))
    (positive.drop ((i.val+1)*n)) (negative.drop ((i.val+1)*n)) (by simp) (sepP.trans sepN.symm)
  have width : i.val+(n-i.val) = n := by have := i.isLt; omega
  simpa only [p,q,sourceP,sourceN,List.length_ofFn,sepP,timeBound,width] using copy

end NPOracle.ProgramSignRowTM
