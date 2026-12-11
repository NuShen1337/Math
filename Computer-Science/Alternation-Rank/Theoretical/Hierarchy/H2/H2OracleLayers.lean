import Theoretical.Hierarchy.H2.H2OracleExposure
import Theoretical.Hierarchy.Advice.RawParityAdviceModel
import Theoretical.Semantic.SemanticGraphCircuitTM

/-! A layered oracle with exactly one accepted certificate per address.
A leading zero addresses an independent Boolean table. At the other
addresses a fixed rule can read all lower layers, including their
certificates. This permits a padded parity computation to be stored. -/

namespace NPOracle.H2Closure.Layered

open Exposure SATQueryCertificate ThresholdEncoding BinaryResidue

noncomputable section

abbrev Rule := Word → Answers → Bool
abbrev Data := Word → Bool × Word

def pack (x : Word) (b : Bool) (v : Word) := frame x (b :: v)

def unpack := Function.invFun fun z : Word × Bool × Word => pack z.1 z.2.1 z.2.2

@[simp] theorem unpack_pack (x : Word) (b : Bool) (v : Word) :
    unpack (pack x b v) = (x,b,v) := by
  have inj : Function.Injective (fun z : Word × Bool × Word => pack z.1 z.2.1 z.2.2) := by
    rintro ⟨a,b,c⟩ ⟨x,y,z⟩ eq
    obtain ⟨rfl, h⟩ := SemanticGraph.frame_eq_iff (a₁ := a) (a₂ := x)
      (b₁ := b :: c) (b₂ := y :: z) eq
    simp only [List.cons.injEq] at h
    rw [h.1,h.2]
  exact Function.leftInverse_invFun inj (x,b,v)

def addr (w : Word) := (unpack w).1

@[simp] theorem addr_pack (x : Word) (b : Bool) (v : Word) : addr (pack x b v) = x := by
  simp [addr]

def takeBits (n : Nat) (v : Word) : Transcript n := fun i => v[i.val]?.getD false

@[simp] theorem prefix_list {n : Nat} (x : Transcript n) :
    takeBits n (List.ofFn x) = x := by
  funext i
  simp [takeBits, i.isLt]

variable (F : Rule) (D : Data)

def key (x : Word) := takeBits (3 * x.length) (D x).2

def label (x : Word) (g : Answers) :=
  if x.headD false then F x g else (D x).1

def entry (x : Word) (g : Answers) := pack x (label F D x g) (List.ofFn (key D x))

def cut : Nat → Answers
  | 0 => fun _ => false
  | h+1 => fun w => if (addr w).length = h
    then decide (w = entry F D (addr w) (cut h)) else cut h w

def oracle (w : Word) := cut F D ((addr w).length + 1) w
def value (x : Word) := label F D x (cut F D x.length)

theorem oracle_iff (w : Word) :
    oracle F D w = true ↔ w = entry F D (addr w) (cut F D (addr w).length) := by
  simp only [oracle, cut, ite_true, decide_eq_true_iff]

theorem read (x : Word) (b : Bool) (v : Word) :
    oracle F D (pack x b v) = true ↔ b = value F D x ∧ v = List.ofFn (key D x) := by
  rw [oracle_iff, addr_pack]
  constructor
  · intro h
    have e := congrArg unpack h
    simpa [entry, value] using e
  · rintro ⟨rfl, rfl⟩
    rfl

theorem short {w : Word} (h : oracle F D w = true) : (addr w).length ≤ w.length := by
  have eq := congrArg List.length ((oracle_iff F D w).mp h)
  simp only [entry, pack, frame, List.length_append, unary_length] at eq
  omega

theorem cut_eq (h : Nat) (w : Word) :
    cut F D h w = if (addr w).length < h then oracle F D w else false := by
  induction h with
  | zero => simp [cut]
  | succ h ih =>
    by_cases e : (addr w).length = h
    · rw [ite_eq_left (by omega), oracle, e]
    simp only [cut, ite_eq_right e, ih, show ((addr w).length < h + 1) = ((addr w).length < h) by
      exact propext (by omega)]

def Same (E : Data) (h : Nat) := ∀ x : Word, x.length < h → D x = E x

theorem cut_same {E : Data} {h : Nat} (eq : Same D E h) : cut F D h = cut F E h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have old := ih (fun w hw => eq w (by omega))
    funext w
    simp only [cut, old]
    split
    · have e : entry F D (addr w) (cut F E h) = entry F E (addr w) (cut F E h) := by
        unfold entry label key
        rw [eq (addr w) (by omega)]
      rw [e]
    · rfl

theorem same {E : Data} {h : Nat} (eq : Same D E h) {w : Word} (hw : w.length < h) :
    oracle F D w = oracle F E w := by
  by_cases fit : (addr w).length < h
  · have ex := congrFun (cut_same F D eq) w
    simpa only [cut_eq, ite_eq_left fit] using ex
  have a : oracle F D w = false := Bool.eq_false_iff.mpr fun yes =>
    fit ((short F D yes).trans_lt hw)
  have b : oracle F E w = false := Bool.eq_false_iff.mpr fun yes =>
    fit ((short F E yes).trans_lt hw)
  exact a.trans b.symm

def input {n : Nat} (x : Transcript n) : Word := false :: List.ofFn x

@[simp] theorem input_length {n : Nat} (x : Transcript n) : (input x).length = n+1 := by
  simp [input]

theorem input_inj {n : Nat} : Function.Injective (input (n := n)) := by
  intro x y e
  simpa [input] using e

theorem input_value {n : Nat} (x : Transcript n) :
    value F D (input x) = (D (input x)).1 := by simp [value, label, input]

private def index (d : Nat) (x : Word) : BoundedWord d := ⟨x.take d, by simp⟩

private theorem unique {u v : Word} (hu : oracle F D u = true) (hv : oracle F D v = true)
    (eq : addr u = addr v) : u = v := by
  have h := (oracle_iff F D u).mp hu
  rw [eq] at h
  exact h.trans ((oracle_iff F D v).mp hv).symm

private theorem prefix_key {n : Nat} {x : Word} {y : Transcript (3*n)}
    (len : n ≤ x.length) (eq : (D x).2 = List.ofFn y) :
    takeBits (3*n) (List.ofFn (key D x)) = y := by
  funext i
  have lt : i.val < 3*x.length := lt_of_lt_of_le i.isLt (Nat.mul_le_mul_left 3 len)
  simp [takeBits, key, eq, lt, i.isLt]

/-- The labels at zero-prefixed addresses of length n+1 are adversarial.
All shorter layers stay fixed, and labels on the other side of the table
are always calculated by F. -/
theorem choose_layer {K : Type} [Fintype K] (q : K → Answers → Finset Word)
    {n d M k : Nat} (fits : n+1 ≤ d)
    (guess : K → Answers → Transcript n → Bool)
    (bound : ∀ a g, (q a g).card + 1 ≤ M)
    (few : Fintype.card K * M ^ k < (2 ^ (3*n)) ^ k)
    (small : Fintype.card K * M ^ k < 2 ^ (2 ^ n)) :
    ∃ E : Data, Same D E (n+1) ∧ ∀ a, ∃ s : Finset Word,
      s.card < k ∧ Learned (cut F D (n+1)) (cut F E d) s ∧
      Checked q (cut F D (n+1)) a (cut F E d) s ∧
      guess a (extend (cut F D (n+1)) s) ≠ fun x => (E (input x)).1 := by
  let base := cut F D (n+1)
  let project := fun w => index d (addr w)
  let token := fun w => takeBits (3*n) (unpack w).2.2
  obtain ⟨σ, y, ok⟩ := avoid q base project token guess bound
    (k := k) (by simpa [Transcript] using few) (by simpa [Transcript] using small)
  let E : Data := fun x =>
    if x.length < n+1 then D x else (y (takeBits n x.tail), List.ofFn (σ (index d x)))
  have old : Same D E (n+1) := fun x h => by simp only [E, ite_eq_left h]
  have labels : (fun x : Transcript n => (E (input x)).1) = y := by
    funext x
    simp [E, input]
  refine ⟨E, old, ?_⟩
  rw [labels]
  have adjust : base = cut F E (n+1) := cut_same F D old
  have mem (w) : cut F E d w = true ↔ (addr w).length < d ∧ oracle F E w = true := by
    rw [cut_eq]
    by_cases h : (addr w).length < d <;> simp [h]
  have more (w) (h : base w = true) : cut F E d w = true := by
    rw [adjust, cut_eq] at h
    split at h
    · exact (mem w).mpr ⟨by omega, h⟩
    contradiction
  have fresh (w) (h : base w = false) (g : cut F E d w = true) :
      ¬ (addr w).length < n+1 := by
    intro lt
    rw [adjust, cut_eq, ite_eq_left lt, ((mem w).mp g).2] at h
    contradiction
  apply ok (cut F E d) more
  · intro w h g
    have hi := fresh w h g
    have he := (oracle_iff F E w).mp ((mem w).mp g).2
    have e := congrArg (fun u => (unpack u).2.2) he
    simp only [entry, unpack_pack] at e
    unfold token
    rw [e]
    exact (prefix_key E (x := addr w) (n := n) (by omega)
      (y := σ (index d (addr w))) (by simp only [E, ite_eq_right hi])).symm
  · intro u v _ hu _ hv he
    obtain ⟨lu, gu⟩ := (mem _).mp hu
    obtain ⟨lv, gv⟩ := (mem _).mp hv
    apply unique F E gu gv
    simpa only [project, index, Subtype.mk.injEq,
      List.take_of_length_le lu.le, List.take_of_length_le lv.le] using he

end
end NPOracle.H2Closure.Layered
