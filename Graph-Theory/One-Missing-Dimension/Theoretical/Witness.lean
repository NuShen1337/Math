import Theoretical.Shift
import Mathlib.Logic.Equiv.Fintype
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # Extending the partial shift to a solution of all sign equations -/

noncomputable section
namespace TreeRank.Binary
open Matrix
open scoped Matrix

universe u
variable {K : Type u} [Field K] {T : Type} [Fintype T] [DecidableEq T]

structure Seed (K : Type u) (T : Type) where
  P : Mat K T
  Q : Mat K T
  R : Bool → Mat K T
  L : Letter → Mat K T

namespace Seed

def maskOf (s : Seed K T) : Base → Mat K T
  | .p => s.P
  | .q => s.Q
  | .a => s.P * s.Q
  | .r b => s.R b
  | .letter _ => 0

def value (s : Seed K T) : Base → Mat K T
  | .letter l => s.L l
  | x => signOf (s.maskOf x)

variable [StarRing K]

structure Good (s : Seed K T) (d : ℕ) : Prop where
  p : s.P * s.P = s.P
  q : s.Q * s.Q = s.Q
  r : ∀ b, s.R b * s.R b = s.R b
  ps : s.Pᴴ = s.P
  qs : s.Qᴴ = s.Q
  rs : ∀ b, (s.R b)ᴴ = s.R b
  ls : ∀ l, (s.L l)ᴴ = s.L l
  sq : ∀ l, s.L l * s.L l = 1
  joint : Commute s.P s.Q
  preserve : ∀ b k, Commute s.P (s.L (some b,k))
  trans : ∀ i, advance s.L i * s.maskOf (source i) * retreat s.L i = s.maskOf (target i)
  localEq : ∀ b, advance s.L none * advance s.L (some b) * (s.P * s.Q) =
    advance s.L (some b) * advance s.L none * (s.P * s.Q)
  disj : ∀ b, s.R b * s.R (!b) = 0
  loss : (s.R true + s.R false).rank + d = Fintype.card T

variable {s : Seed K T} {d : ℕ}

theorem Good.a (h : s.Good d) : s.P * s.Q * (s.P * s.Q) = s.P * s.Q := by
  rw [mul_assoc, h.joint.symm.left_comm, h.q, ← mul_assoc, h.p]

theorem Good.astar (h : s.Good d) : (s.P * s.Q)ᴴ = s.P * s.Q := by
  rw [conjTranspose_mul, h.ps, h.qs, h.joint.eq]

theorem Good.valSq (h : s.Good d) (x : Base) : s.value x * s.value x = 1 := by
  cases x
  · exact sign_square h.p
  · exact sign_square h.q
  · exact sign_square h.a
  · exact sign_square (h.r _)
  · exact h.sq _

theorem Good.valStar (h : s.Good d) (x : Base) : (s.value x)ᴴ = s.value x := by
  cases x
  · exact sign_star h.ps
  · exact sign_star h.qs
  · exact sign_star h.astar
  · exact sign_star (h.rs _)
  · exact h.ls _

theorem Good.valTrans (h : s.Good d) (i : Axis) :
    advance s.L i * s.value (source i) * retreat s.L i = s.value (target i) := by
  have hs : s.value (source i) = signOf (s.maskOf (source i)) := by cases i <;> rfl
  have ht : s.value (target i) = signOf (s.maskOf (target i)) := by cases i <;> rfl
  rw [hs, ht, signOf, signOf, mul_sub, mul_add, mul_one, sub_mul, add_mul,
    h.trans, forth_back h.sq]

def mid (s : Seed K T) (i : Axis) := s.L (i,true) * s.value (source i) * s.L (i,true)
def ctl (s : Seed K T) (l : Letter) := block (s.L l) (1 : Mat K T)
def flip (K : Type u) [Field K] (T : Type) [DecidableEq T] : Mat K (T ⊕ T) := off 1 1
def axis (K : Type u) [Field K] (T : Type) [DecidableEq T] : Mat K (T ⊕ T) := block 1 (-1)
def walk (s : Seed K T) := march s.ctl (flip K T)
def both (s : Seed K T) := block (s.P * s.Q) (s.P * s.Q)

def extend (s : Seed K T) : Name → Mat K (T ⊕ T)
  | .base x => block (s.value x) (s.value x)
  | .z => axis K T
  | .flip => flip K T
  | .neg => -(axis K T)
  | .ctl l => s.ctl l
  | .mid i => block (s.mid i) (s.mid i)
  | .path b n => s.walk b (n.val + 1)
  | .check _ => control s.both (flip K T)

theorem Good.ctlSq (h : s.Good d) (l) : s.ctl l * s.ctl l = 1 := by
  simp [ctl, h.sq]

theorem Good.midSq (h : s.Good d) (i) : s.mid i * s.mid i = 1 :=
  conj_square (h.sq _) (h.valSq _)

theorem Good.walkSq (h : s.Good d) (b n) : s.walk b n * s.walk b n = 1 :=
  march_sq h.ctlSq (by simp [flip]) b n

theorem Good.walkStar (h : s.Good d) (b n) : (s.walk b n)ᴴ = s.walk b n :=
  march_star (L := s.ctl) (f := flip K T)
    (by intro l; simp [star_eq_conjTranspose, ctl, h.ls]) (by simp [star_eq_conjTranspose, flip]) b n

omit [StarRing K] in
theorem both_comm (s : Seed K T) : Commute s.both (flip K T) := by
  simp [Commute, SemiconjBy, both, flip]

theorem Good.extendSq (h : s.Good d) (x : Name) : s.extend x * s.extend x = 1 := by
  cases x with
  | check b =>
    have he : s.both * s.both = s.both := by simp [both, h.a]
    rw [extend, control_mul he s.both_comm, show flip K T * flip K T = 1 by simp [flip]]
    simp [control]
  | _ => simp [extend, axis, flip, h.valSq, h.midSq, h.ctlSq, h.walkSq]

theorem Good.extendStar (h : s.Good d) (x : Name) : star (s.extend x) = s.extend x := by
  have hf : (flip K T)ᴴ = flip K T := by simp [flip]
  have ha : s.bothᴴ = s.both := by simp [both, h.astar]
  cases x with
  | check b =>
    simp only [star_eq_conjTranspose, extend, control, conjTranspose_add, conjTranspose_sub,
      conjTranspose_mul, conjTranspose_one, hf, ha, s.both_comm.eq]
  | _ => simp [star_eq_conjTranspose, extend, axis, hf, h.valStar, mid, h.ls, mul_assoc, ctl,
      h.walkStar]

omit [StarRing K] in
theorem walk_end (s : Seed K T) (b : Bool) :
    s.walk b 8 = off (word s.L b) (reverseWord s.L b) := by
  simp [walk, march_end, word, reverseWord, retreat, advance, ctl, flip]

theorem Good.end_on (h : s.Good d) (b : Bool) : s.walk b 8 * s.both = flip K T * s.both := by
  rw [s.walk_end, both, off_block, flip, off_block, one_mul, (word_fix h.sq b).mpr (h.localEq b),
    reverse_fix h.sq b (h.localEq b)]

theorem Good.on_end (h : s.Good d) (b : Bool) : s.both * s.walk b 8 = s.both * flip K T := by
  simpa only [conjTranspose_mul, show s.bothᴴ = s.both by simp [both,h.astar], h.walkStar,
    show (flip K T)ᴴ = flip K T by simp [flip]] using congrArg Matrix.conjTranspose (h.end_on b)

theorem Good.conjugate (h : s.Good d) (j : Rel) : Conj s.extend (sys.rel j) := by
  cases j with
  | transport i k =>
    cases k
    · have ht := h.valTrans i
      simp only [Conj, sys, rel, extend, value, block_mul, mid]
      simp only [value, advance, retreat, mul_assoc] at ht
      simp only [mul_assoc, ht]
    · simp [Conj, sys, rel, extend, value, mid]
  | swap => simp [Conj, sys, rel, extend, flip, axis, block_neg]
  | route b n =>
    have he : s.extend (previous b n) = s.walk b n.val := by
      unfold previous
      split
      next hz => rw [hz]; rfl
      next hz =>
        rw [extend]
        simp only [Nat.sub_add_cancel (show 1 ≤ n.val by omega)]
    change s.ctl (step b n.val) * s.extend (previous b n) * s.ctl (step b n.val) =
      s.walk b (n.val + 1)
    rw [he]
    rfl

variable [NeZero (2 : K)]

omit [StarRing K] in
theorem axis_pos : pos (axis K T) = block (1 : Mat K T) (0 : Mat K T) := by
  rw [axis, pos_block, pos_neg, pos_one, sub_self]

theorem Good.valid (h : s.Good d) (i : Law) : Valid s.extend (sys.gate i) := by
  cases i with
  | intersection =>
    have hc := (sign_comm (sign_comm h.joint).symm).symm
    simp only [Valid, sys, gate, extend, value, maskOf, Rule.eval, pos_block, pos_sign,
      block_mul, sign_block, and_true]
    exact show Commute _ _ by
      unfold Commute SemiconjBy; rw [block_mul, block_mul, hc.eq]
  | preserve b k =>
    have hc := sign_comm (h.preserve b k)
    simp [Valid, sys, gate, extend, value, maskOf, Rule.eval, Commute, SemiconjBy, hc.eq]
  | commute k x =>
    cases k <;> simp [Valid, sys, gate, extend, Rule.eval, Commute, SemiconjBy, axis, flip]
  | opposite => exact ⟨Commute.refl _, rfl⟩
  | control l =>
    simp only [Valid, sys, gate, extend, value, Rule.eval, control, axis_pos]
    constructor
    · simp [Commute, SemiconjBy, axis]
    · rw [block_mul, show (1 : Mat K (T ⊕ T)) = block (1 : Mat K T) (1 : Mat K T)
        from block_one.symm, block_sub, block_add]
      simp [ctl]
  | compare b k =>
    have hc : Commute s.both (s.walk b 8) := by
      rw [Commute, SemiconjBy, h.on_end, h.end_on, s.both_comm.eq]
    have he : s.extend (.base .a) = signOf s.both := (sign_block _ _).symm
    cases k
    · exact ⟨by change Commute (s.extend (.base .a)) (flip K T); rw [he]; exact sign_comm s.both_comm,
        by change control (pos (s.extend (.base .a))) (flip K T) = control s.both (flip K T)
           rw [he, pos_sign]⟩
    · exact ⟨by change Commute (s.extend (.base .a)) (s.walk b 8); rw [he]; exact sign_comm hc,
        by change control (pos (s.extend (.base .a))) (s.walk b 8) = control s.both (flip K T)
           rw [he, pos_sign, control, control, h.on_end]⟩

theorem Good.witness (h : s.Good d) : ConjWitness sys s.extend (2 * d) := by
  refine ⟨⟨⟨⟨h.extendSq, h.valid, ?_⟩, h.extendStar⟩, ?_⟩, h.conjugate⟩
  · intro b
    simp only [sys, extend, value, maskOf, pos_block, pos_sign, block_mul, h.disj, block_zero]
  · simp only [sys, extend, value, maskOf, pos_block, pos_sign, block_add, rank_block,
      Fintype.card_sum]
    have := h.loss
    omega

end Seed
end TreeRank.Binary
end

/-! # Permutations and coordinate projections -/

noncomputable section
namespace TreeRank
open Equiv
open scoped Matrix

namespace Reflect
variable {T : Type} (f : Perm T)

private def origin (x : T) : T := (Quotient.mk (Perm.SameCycle.setoid f) x).out

private theorem belongs (x : T) : f.SameCycle (origin f x) x :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (Perm.SameCycle.setoid f) x))

private theorem common {x y : T} (h : f.SameCycle x y) : origin f x = origin f y :=
  congrArg Quotient.out (Quotient.sound (s := Perm.SameCycle.setoid f) h)

private def index (x : T) : ℤ := (belongs f x).choose

private theorem coord (x : T) : (f ^ index f x) (origin f x) = x := (belongs f x).choose_spec

private def reflect (x : T) := (f ^ (-index f x)) (origin f x)

private theorem reflected (x : T) (n : ℤ) :
    reflect f ((f ^ n) (origin f x)) = (f ^ (-n)) (origin f x) := by
  let y := (f ^ n) (origin f x)
  have ho : origin f y = origin f x := common f
    (Perm.sameCycle_zpow_left.mpr (belongs f x))
  have he := coord f y
  rw [ho] at he
  change (f ^ (-index f y)) (origin f y) = _
  rw [ho]
  apply (f ^ (index f y + n)).injective
  rw [← Perm.mul_apply, ← Perm.mul_apply, ← zpow_add, ← zpow_add,
    show index f y + n + -index f y = n by omega, add_neg_cancel_right, he]

private theorem invol (x : T) : reflect f (reflect f x) = x := by
  change reflect f ((f ^ (-index f x)) (origin f x)) = x
  rw [reflected, neg_neg, coord]

private theorem other (x : T) : f (reflect f (f (reflect f x))) = x := by
  have he : f (reflect f x) = (f ^ (1 + -index f x)) (origin f x) := by
    rw [zpow_add, Perm.mul_apply, zpow_one]
    rfl
  rw [he, reflected]
  calc
    _ = (f ^ (1 + -(1 + -index f x))) (origin f x) := by rw [zpow_add, Perm.mul_apply, zpow_one]
    _ = x := by rw [show (1 : ℤ) + -(1 + -index f x) = index f x by omega, coord]

/-- Reflect each orbit about a chosen origin, then use the adjacent reflection. -/
theorem factors : ∃ a b : Perm T, a * a = 1 ∧ b * b = 1 ∧ a * b = f := by
  let s := Function.Involutive.toPerm (reflect f) (invol f)
  refine ⟨f * s, s, ?_, ?_, ?_⟩
  · ext x
    exact other f x
  · ext x
    exact invol f x
  · ext x
    exact congrArg f (invol f x)

end Reflect

variable {T : Type} [Fintype T] [DecidableEq T]
universe u
variable (K : Type u) [Field K]

def pm (f : Perm T) : Mat K T := Matrix.of fun i j => if i = f j then 1 else 0

omit [Fintype T] in
theorem pm_one : pm K (1 : Perm T) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [pm, Matrix.one_apply, h]

theorem pm_mul (f g : Perm T) : pm K f * pm K g = pm K (f * g) := by
  ext i j
  simp [pm, Matrix.mul_apply, mul_ite]
  split_ifs with h <;> simp [h]

theorem pm_sq {f : Perm T} (h : f * f = 1) : pm K f * pm K f = 1 := by
  rw [pm_mul, h, pm_one]

omit [Fintype T] in
theorem pm_star [StarRing K] {f : Perm T} (h : f * f = 1) : (pm K f)ᴴ = pm K f := by
  ext i j
  have he : j = f i ↔ i = f j := by
    rw [eq_comm (a := j), ← f.injective.eq_iff, ← Perm.mul_apply, h, Perm.one_apply]
  simp only [pm, Matrix.conjTranspose_apply, Matrix.of_apply, he]
  split_ifs <;> simp

omit [Fintype T] in
theorem pm_entry (f : Perm T) (i j : T) :
    pm K f i j = if i = f j then 1 else 0 := by
  rfl

theorem pm_transport (f : Perm T) {p q : T → Prop} (h : ∀ j, p j ↔ q (f j)) :
    pm K f * mask K p = mask K q * pm K f := by
  classical
  ext i j
  rw [mask, mask, Matrix.mul_diagonal, Matrix.diagonal_mul, pm_entry]
  by_cases he : i = f j
  · subst i
    simp [h]
  · simp [he]

theorem pm_move (f : Perm T) {p q : T → Prop} (h : ∀ j, p j ↔ q (f j)) :
    pm K f * mask K p * pm K f⁻¹ = mask K q := by
  rw [pm_transport K f h, Matrix.mul_assoc, pm_mul, mul_inv_cancel, pm_one, Matrix.mul_one]

theorem pm_agree {f g : Perm T} {p : T → Prop} (h : ∀ i, p i → f i = g i) :
    pm K f * mask K p = pm K g * mask K p := by
  classical
  ext i j
  rw [mask, Matrix.mul_diagonal, Matrix.mul_diagonal, pm_entry, pm_entry]
  by_cases hp : p j
  · rw [h j hp]
  · simp [hp]

end TreeRank
end

/-! # Finite binary trees

The empty word is the only point outside both ranges. Prepending a zero
and appending a bit commute wherever the two prescribed actions apply.
-/

noncomputable section
namespace TreeRank.Tree
open Equiv

variable {k : ℕ}

theorem card (k : ℕ) : Fintype.card (Node k) + 1 = 2 ^ (k+1) := by
  induction k with
  | zero => rw [Fintype.card_unique]; decide
  | succ k ih =>
    rw [← Fintype.card_congr (succEquiv k), Fintype.card_option, Fintype.card_prod,
      Fintype.card_bool, pow_succ _ (k+1)]
    omega

def inner (w : Node k) := w.val.length < k
def starts (w : Node k) := ∃ t, w.val = false :: t
def ends (b : Bool) (w : Node k) := ∃ t, w.val.reverse = b :: t

private def attach (w : {x : Node k // inner x}) : Node k :=
  ⟨false :: w.val.val, by simpa [inner] using w.property⟩

private theorem inject : Function.Injective (@attach k) := by
  intro a b h
  have he := congrArg (fun x : Node k => x.val) h
  simp only [attach, List.cons.injEq, true_and] at he
  exact Subtype.ext (Subtype.ext he)

theorem prefix_exists (k : ℕ) :
    ∃ f : Perm (Node k), ∀ w, inner w → (f w).val = false :: w.val := by
  obtain ⟨f,h⟩ := Perm.exists_extending_pair (fun w : {x : Node k // inner x} => w.val)
    attach Subtype.val_injective inject
  exact ⟨f,fun w hw => congrArg (fun z : Node k => z.val) (h ⟨w,hw⟩)⟩

theorem prefix_image {f : Perm (Node k)} (hf : ∀ w, inner w → (f w).val = false :: w.val)
    (w : Node k) : inner w ↔ starts (f w) := by
  refine ⟨fun h => ⟨_, hf w h⟩, ?_⟩
  rintro ⟨t,ht⟩
  have hh := (f w).property
  rw [ht, List.length_cons] at hh
  let v : Node k := ⟨t, by omega⟩
  have hv : inner v := hh
  have he : w = v := f.injective (Subtype.ext (ht.trans (hf v hv).symm))
  exact he.symm ▸ hv

def rev (w : Node k) : Node k := ⟨w.val.reverse, by simpa using w.property⟩

def twistList (i : Bool) : List Bool → List Bool
  | [] => []
  | b :: t => (b ^^ i) :: t.reverse

theorem twist_len (i : Bool) (l : List Bool) : (twistList i l).length = l.length := by
  cases l <;> simp [twistList]

def twist (i : Bool) (w : Node k) : Node k :=
  ⟨twistList i w.val, by rw [twist_len]; exact w.property⟩

theorem rev_twice : Function.Involutive (@rev k) := by
  intro w
  exact Subtype.ext (List.reverse_reverse _)

theorem twist_twice (i : Bool) : Function.Involutive (@twist k i) := by
  rintro ⟨l,h⟩
  apply Subtype.ext
  cases l with
  | nil => rfl
  | cons b t => cases i <;> cases b <;> simp [twist, twistList]

def flipHead (k : ℕ) (b : Bool) := Function.Involutive.toPerm (@twist k b) (twist_twice b)
def flipAll (k : ℕ) := Function.Involutive.toPerm (@rev k) rev_twice
def rotate (k : ℕ) (b : Bool) := flipAll k * flipHead k b

theorem flipHead_sq (k : ℕ) (b : Bool) : flipHead k b * flipHead k b = 1 := by
  ext w
  exact twist_twice b w

theorem flipAll_sq (k : ℕ) : flipAll k * flipAll k = 1 := by
  ext w
  exact rev_twice w

theorem flipHead_inner (b : Bool) (w : Node k) : inner w ↔ inner (flipHead k b w) := by
  change _ ↔ (twistList b w.val).length < k
  rw [twist_len]; rfl

theorem flipAll_inner (w : Node k) : inner w ↔ inner (flipAll k w) := by
  change _ ↔ w.val.reverse.length < k
  rw [List.length_reverse]; rfl

theorem rotate_inner (b : Bool) (w : Node k) : inner w ↔ inner (rotate k b w) :=
  (flipHead_inner b w).trans (flipAll_inner _)

theorem rotate_image (i : Bool) (w : Node k) : starts w ↔ ends i (rotate k i w) := by
  change (∃ t, w.val = false :: t) ↔ ∃ t, (twistList i w.val).reverse.reverse = i :: t
  rw [List.reverse_reverse]
  cases w.val with
  | nil => simp [twistList]
  | cons b t => cases b <;> cases i <;> simp [twistList]

theorem rotate_append (i : Bool) (w : Node k) (t : List Bool) (h : w.val = false :: t) :
    (rotate k i w).val = t ++ [i] := by
  change (twistList i w.val).reverse = _
  simp [h, twistList]

theorem commute_inner {f : Perm (Node k)} (hf : ∀ w, inner w → (f w).val = false :: w.val)
    (b : Bool) (w : Node k) (h : inner w ∧ starts w) :
    (f * rotate k b) w = (rotate k b * f) w := by
  obtain ⟨t,ht⟩ := h.2
  apply Subtype.ext
  rw [Perm.mul_apply, Perm.mul_apply, rotate_append b (f w) w.val (hf w h.1),
    hf _ ((rotate_inner _ _).mp h.1), rotate_append b w t ht, ht]
  rfl

theorem ends_disj (i : Bool) (w : Node k) (h : ends i w) (h' : ends (!i) w) : False := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨v,hv⟩ := h'
  have he := (List.cons.inj (ht.symm.trans hv)).1
  cases i <;> contradiction

theorem partition (w : Node k) : ends true w ∨ ends false w ↔ w ≠ root k := by
  constructor
  · rintro h rfl
    simp [ends, root] at h
  · intro h
    unfold ends
    cases he : w.val.reverse with
    | nil => exact (h (Subtype.ext (List.reverse_eq_nil_iff.mp he))).elim
    | cons b t => cases b <;> simp

end TreeRank.Tree
end

/-! # One missing dimension before the three doublings -/

noncomputable section
namespace TreeRank.Tree
open Equiv Binary

universe u
variable (K : Type u) [Field K] {k : ℕ}

def permutation (a b : Perm (Node k)) : Letter → Perm (Node k)
  | (none,false) => a
  | (none,true) => b
  | (some _,false) => flipAll k
  | (some i,true) => flipHead k i

def seed (a b : Perm (Node k)) : Seed K (Node k) where
  P := mask K inner
  Q := mask K starts
  R i := mask K (ends i)
  L l := pm K (permutation a b l)

theorem loss (k : ℕ) :
    (mask K (@ends k true) + mask K (@ends k false)).rank + 1 = Fintype.card (Node k) := by
  classical
  have he : mask K (@ends k true) + mask K (@ends k false) =
      mask K (fun w => w ≠ root k) := by
    rw [mask, mask, mask, Matrix.diagonal_add]
    congr 1
    ext w
    have hn : ¬(ends true w ∧ ends false w) := fun h => ends_disj true w h.1 h.2
    rw [← partition]
    split_ifs <;> simp_all
  have hpos : 0 < Fintype.card (Node k) := Fintype.card_pos_iff.mpr ⟨root k⟩
  rw [he, rank_mask]
  change Fintype.card {w : Node k // ¬ w = root k} + 1 = _
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  omega

theorem matrixInverse {X : Type} [Fintype X] [DecidableEq X] (L : Letter → Mat K X)
    (hs : ∀ l, L l * L l = 1) (i : Axis) {f : Perm X} (hf : advance L i = pm K f) :
    retreat L i = pm K f⁻¹ := by
  have ha : advance L i * pm K f⁻¹ = 1 := by rw [hf, pm_mul, mul_inv_cancel, pm_one]
  calc
    retreat L i = retreat L i * (advance L i * pm K f⁻¹) := by rw [ha, mul_one]
    _ = pm K f⁻¹ := by rw [← mul_assoc, back_forth hs, one_mul]

variable [StarRing K]

theorem good (a b : Perm (Node k)) (ha : a * a = 1) (hb : b * b = 1)
    (hf : ∀ w, inner w → ((a * b) w).val = false :: w.val) : (seed K a b).Good 1 := by
  let s := seed K a b
  have hp (l : Letter) : permutation a b l * permutation a b l = 1 := by
    rcases l with ⟨_ | i, _ | _⟩
    · exact ha
    · exact hb
    · exact flipAll_sq k
    · exact flipHead_sq k i
  have hs (l : Letter) : s.L l * s.L l = 1 := pm_sq K (hp l)
  have hv : advance s.L none = pm K (a * b) := pm_mul K a b
  have hu (i : Bool) : advance s.L (some i) = pm K (rotate k i) :=
    pm_mul K (flipAll k) (flipHead k i)
  refine ⟨mask_mul _, mask_mul _, fun _ => mask_mul _, mask_star _, mask_star _,
    fun _ => mask_star _, fun l => pm_star K (hp l), hs, ?_, ?_, ?_, ?_,
    fun i => mask_disj (ends_disj i), loss K k⟩
  · change mask K (@inner k) * mask K starts = mask K starts * mask K inner
    rw [mask_inter, mask_inter]
    simp only [and_comm]
  · intro i j
    cases j
    · exact (pm_transport K (flipAll k) flipAll_inner).symm
    · exact (pm_transport K (flipHead k i) (flipHead_inner i)).symm
  · intro i
    cases i with
    | none =>
      change advance s.L none * mask K inner * retreat s.L none = mask K starts
      rw [matrixInverse K s.L hs _ hv, hv]
      exact pm_move K (a * b) (prefix_image hf)
    | some i =>
      change advance s.L (some i) * mask K starts * retreat s.L (some i) = mask K (ends i)
      rw [matrixInverse K s.L hs _ (hu i), hu]
      exact pm_move K (rotate k i) (rotate_image i)
  · intro i
    change advance s.L none * advance s.L (some i) * (mask K inner * mask K starts) =
      advance s.L (some i) * advance s.L none * (mask K inner * mask K starts)
    rw [hv, hu, pm_mul, pm_mul, mask_inter]
    exact pm_agree K (commute_inner hf i)

theorem seed_exists (k : ℕ) : ∃ s : Seed K (Node k), s.Good 1 := by
  obtain ⟨f,hf⟩ := prefix_exists k
  obtain ⟨a,b,ha,hb,rfl⟩ := Reflect.factors f
  exact ⟨_, good K a b ha hb hf⟩

end TreeRank.Tree

namespace TreeRank.Binary
open TreeRank.Tree

set_option synthInstance.maxSize 2048

theorem ambient_size (k : ℕ) : Fintype.card (Ambient k) = 8 * Fintype.card (Node k) := by
  simp only [Ambient, Twice, Fintype.card_sum]
  omega

theorem packing (K : Type*) [Field K] [StarRing K] [NeZero (2 : K)] (k : ℕ) :
    ∃ P : Vtx → Mat K (Ambient k), OrthPacking board.graph P ∧
      (∑ i, (P i).rank) + 8 = Fintype.card Grp * Fintype.card (Ambient k) := by
  obtain ⟨s, hs⟩ := seed_exists K k
  obtain ⟨Z, h⟩ := compile_witness hs.witness
  exact ⟨_, assemble_orth h.toSymSolution, assembled_rank h.toSymSolution h.loss⟩

end TreeRank.Binary
end
