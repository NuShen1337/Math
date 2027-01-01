import Theoretical.Models

/-! # Binary signs, projections and Boolean constraints

All identities in this file are algebraic. In particular the reverse
direction will work for oblique projections over non-ordered fields.
-/

noncomputable section
namespace TreeRank
open Module Matrix
open scoped Matrix

universe u v

abbrev TwoUnit (A : Type*) [Ring A] := Fact (IsUnit (2 : A))

theorem twoUnit_of_field (K : Type u) [Field K] [NeZero (2 : K)]
    (A : Type v) [Ring A] [Algebra K A] : TwoUnit A := by
  constructor
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : K))).map (algebraMap K A)

instance twoUnitMat {K : Type u} [Field K] [NeZero (2 : K)] {I : Type}
    [DecidableEq I] [Fintype I] : TwoUnit (Mat K I) := twoUnit_of_field K _

instance twoUnitEnd {K : Type u} [Field K] [NeZero (2 : K)] {E : Type v} [AddCommGroup E]
    [Module K E] : TwoUnit (End K E) := twoUnit_of_field K _

variable {A : Type*} [Ring A]

def signOf (p : A) := p + p - 1

theorem sign_square {p : A} (h : p * p = p) : signOf p * signOf p = 1 := by
  simp only [signOf, sub_mul, add_mul, mul_sub, mul_add, h, one_mul, mul_one]
  abel

theorem sign_star [StarRing A] {p : A} (h : star p = p) :
    star (signOf p) = signOf p := by simp [signOf, h]

theorem sign_comm {x y : A} (h : Commute x y) : Commute (signOf x) y :=
  (h.add_left h).sub_left (Commute.one_left _)

theorem sign_action {x p : A} (h : p * x = x) : signOf p * x = x := by
  simp [signOf, sub_mul, add_mul, h]

theorem sign_kill {x p : A} (h : p * x = 0) : signOf p * x = -x := by
  simp [signOf, sub_mul, add_mul, h]

def pol (b : Bool) (a : A) := if b then a else -a

/-- A controlled action, with the identity on the negative branch. -/
def control (p y : A) := p * y + (1 - p)

variable [TwoUnit A]

theorem twoUnit (A : Type*) [Ring A] [TwoUnit A] : IsUnit (2 : A) := Fact.out

def pos (x : A) := ↑(twoUnit A).unit⁻¹ * (x + 1)

theorem two_pos (x : A) : 2 * pos x = x + 1 := by
  rw [pos, ← mul_assoc, (twoUnit A).mul_val_inv, one_mul]

@[simp] theorem sign_pos (x : A) : signOf (pos x) = x := by
  rw [signOf, ← two_mul, two_pos, add_sub_cancel_right]

@[simp] theorem pos_sign (p : A) : pos (signOf p) = p := by
  apply (twoUnit A).mul_left_cancel
  rw [two_pos, signOf, sub_add_cancel, two_mul]

@[simp] theorem pos_one : pos (1 : A) = 1 := by
  apply (twoUnit A).mul_left_cancel
  rw [two_pos, two_mul]

theorem pos_neg (x : A) : pos (-x) = 1 - pos x := by
  apply (twoUnit A).mul_left_cancel
  rw [two_pos, mul_sub, two_pos, two_mul]
  abel

theorem pos_star [StarRing A] (x : A) : star (pos x) = pos (star x) := by
  apply (twoUnit A).mul_left_cancel
  rw [two_pos, two_mul]
  simpa only [two_mul, star_add, star_one] using congrArg star (two_pos x)

theorem pos_map {B : Type*} [Ring B] [TwoUnit B] (f : A →+* B) (x : A) :
    f (pos x) = pos (f x) := by
  apply (twoUnit B).mul_left_cancel
  rw [two_pos, ← map_one f, ← map_add, ← two_pos, map_mul, map_ofNat]

theorem pos_comm {x y : A} (h : Commute x y) : Commute (pos x) y := by
  apply (twoUnit A).mul_left_cancel
  rw [← mul_assoc, two_pos, ← mul_assoc, two_mul y, ← mul_two, mul_assoc y,
    two_pos, add_mul, mul_add, one_mul, mul_one, h.eq]

theorem pos_comm_both {x y : A} (h : Commute x y) : Commute (pos x) (pos y) :=
  (pos_comm (pos_comm h).symm).symm

theorem pos_action {x a : A} {b : Bool} (h : x * a = pol b a) :
    pos x * a = if b then a else 0 := by
  apply (twoUnit A).mul_left_cancel
  rw [← mul_assoc, two_pos, add_mul, one_mul, h]
  cases b <;> simp [pol, two_mul]

theorem pos_idem {x : A} (h : x * x = 1) : pos x * pos x = pos x := by
  have h' : x * pos x = pos x := by
    apply (twoUnit A).mul_left_cancel
    rw [← mul_assoc, two_mul x, ← mul_two, mul_assoc x, two_pos, mul_add, h,
      mul_one, add_comm]
  exact pos_action (b := true) h'

def bit (x : A) (b : Bool) := if b then pos x else 1 - pos x

theorem bit_comm {x y : A} (h : Commute x y) (b c : Bool) :
    Commute (bit x b) (bit y c) := by
  have ht := pos_comm_both h
  have h' : Commute (bit x b) (pos y) := by
    cases b
    · exact (Commute.one_left _).sub_left ht
    · exact ht
  cases c
  · exact (Commute.one_right _).sub_right h'
  · exact h'

theorem bit_star [StarRing A] {x : A} (h : star x = x) (b : Bool) :
    star (bit x b) = bit x b := by cases b <;> simp [bit, pos_star, h]

theorem bit_sum (x : A) : bit x false + bit x true = 1 := by simp [bit]

theorem bit_idem {x : A} (h : x * x = 1) (b : Bool) : bit x b * bit x b = bit x b := by
  cases b <;> simp [bit, mul_sub, sub_mul, pos_idem h]

theorem bit_eigen {x : A} (h : x * x = 1) (b : Bool) : x * bit x b = pol b (bit x b) := by
  have he := sign_action (pos_idem h)
  rw [sign_pos] at he
  cases b
  · simp only [bit, Bool.false_eq_true, ↓reduceIte, pol, mul_sub, mul_one, he]
    have := two_pos x
    rw [two_mul] at this
    rw [neg_sub, sub_eq_sub_iff_add_eq_add, this]
  · exact he

theorem bit_excludes {x a : A} {b : Bool} (h : x * a = pol b a) :
    bit x (!b) * a = 0 := by
  cases b <;> simp [bit, sub_mul, pos_action h]

theorem bit_zero {x : A} (h : x * x = 1) {b c : Bool} (hb : b ≠ c) :
    bit x b * bit x c = 0 := by
  rw [show b = !c by cases b <;> cases c <;> simp_all]
  exact bit_excludes (bit_eigen h c)

def Rule.eval : Rule → A → A → A
  | .prod, x, y => x * y
  | .pass, x, _ => x
  | .opp, x, _ => -x
  | .meet, x, y => signOf (pos x * pos y)
  | .select, x, y => control (pos x) y

variable {X : Type}

def Valid (S : X → A) (g : Gate X) : Prop :=
  Commute (S g.x) (S g.y) ∧ g.rule.eval (S g.x) (S g.y) = S g.z

theorem eval_on {x y a : A} {b c : Bool} (hx : x * a = pol b a)
    (hy : y * a = pol c a) (g : Rule) :
    g.eval x y * a = pol (g.truth b c) a := by
  have hp := pos_action hx
  have hq := pos_action hy
  cases g <;> cases b <;> cases c <;>
    simp [Rule.eval, Rule.truth, control, signOf, mul_assoc, sub_mul, add_mul,
      hx, hy, hp, hq, pol] at *

theorem pos_block {K : Type u} [Field K] [NeZero (2 : K)] {I J : Type}
    [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    (a : Mat K I) (b : Mat K J) : pos (block a b) = block (pos a) (pos b) := by
  apply (twoUnit (Mat K (I ⊕ J))).mul_left_cancel
  rw [two_pos, two_mul, block_add, ← two_mul, ← two_mul, two_pos, two_pos, ← block_add, block_one]

theorem sign_block {K : Type u} [Field K] {I J : Type} [DecidableEq I] [DecidableEq J]
    [Fintype I] [Fintype J] (a : Mat K I) (b : Mat K J) : signOf (block a b) = block (signOf a) (signOf b) := by
  simp only [signOf, block_add, ← block_sub, block_one]

theorem Valid.map {B : Type*} [Ring B] [TwoUnit B] {S : X → A} {g : Gate X}
    (h : Valid S g) (f : A →+* B) : Valid (fun i => f (S i)) g := by
  refine ⟨h.1.map f, ?_⟩
  dsimp only
  rw [← h.2]
  cases g.rule <;> simp [Rule.eval, control, signOf, pos_map]

omit [TwoUnit A] in
theorem commute_of_square {x y z : A} (hx : x * x = 1) (hy : y * y = 1)
    (hz : z * z = 1) (h : x * y = z) : Commute x y := by
  subst z
  have he := congrArg (fun a => x * a * y) hz
  simp only [← mul_assoc, hx, one_mul, mul_one] at he
  rw [mul_assoc _ y y, hy, mul_one] at he
  exact he.symm

theorem prod_valid {S : X → A} (hs : ∀ i, S i * S i = 1) (x y z : X)
    (h : S x * S y = S z) : Valid S ⟨.prod, x, y, z⟩ :=
  ⟨commute_of_square (hs x) (hs y) (hs z) h, h⟩

omit [TwoUnit A] in
theorem commute_pol {x y a : A} {b c : Bool} (hx : x * a = pol b a)
    (hy : y * a = pol c a) : x * y * a = y * x * a := by
  cases b <;> cases c <;> simp [mul_assoc, hx, hy, pol] at *

def joint (x y : A) (bc : Bool × Bool) := bit x bc.1 * bit y bc.2

theorem joint_x {x : A} (hx : x * x = 1) (y : A) (bc : Bool × Bool) :
    x * joint x y bc = pol bc.1 (joint x y bc) := by
  rw [joint, ← mul_assoc, bit_eigen hx]
  cases bc.1 <;> simp [pol]

theorem joint_y {x y : A} (hy : y * y = 1) (hc : Commute x y) (bc : Bool × Bool) :
    y * joint x y bc = pol bc.2 (joint x y bc) := by
  rw [joint, (bit_comm hc _ _).eq, ← mul_assoc, bit_eigen hy]
  cases bc.2 <;> simp [pol]

theorem joint_full (x y : A) : (∑ bc : Bool × Bool, joint x y bc) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [joint, Fintype.sum_bool, ← mul_add, ← add_mul]
  simp [bit]

theorem joint_star [StarRing A] {x y : A} (hx : star x = x) (hy : star y = y)
    (hc : Commute x y) (bc : Bool × Bool) : star (joint x y bc) = joint x y bc := by
  rw [joint, star_mul, bit_star hx, bit_star hy, (bit_comm hc _ _).eq]

theorem joint_pair {x y : A} (hx : x * x = 1) (hy : y * y = 1)
    (hc : Commute x y) (bc de : Bool × Bool) :
    joint x y bc * joint x y de = if bc = de then joint x y bc else 0 := by
  simp only [joint, ← mul_assoc]
  rw [mul_assoc (bit x bc.1), (bit_comm hc de.1 bc.2).eq.symm, ← mul_assoc,
    mul_assoc _ (bit y bc.2)]
  by_cases h : bc.1 = de.1
  · by_cases k : bc.2 = de.2
    · rw [Prod.ext h k, ite_eq_left rfl, bit_idem hx, bit_idem hy]
    · rw [bit_zero hy k, mul_zero, ite_eq_right (fun h' => k (congrArg Prod.snd h'))]
  · rw [bit_zero hx h, zero_mul, ite_eq_right (fun h' => h (congrArg Prod.fst h'))]

end TreeRank
end

/-! # From truth tables to a finite graph

Each variable has two vertices. A gate has four vertices recording its two
input bits. A last pair of vertices enforces a complementary pair of outputs.
-/

noncomputable section
namespace TreeRank

variable {X I : Type}

namespace Script
variable (S : Script X I)

theorem edge {v w : Event X I} (h : S.Conflict v w) : S.board.graph.Adj v w := .inr (.inl h)

section Sums
variable [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    {M : Type*} [AddCommMonoid M] (F : Event X I → M)

theorem sum_var (x : X) :
    ∑ v ∈ S.board.cells (.inl x), F v = F (var x true) + F (var x false) := by
  unfold Board.cells
  rw [Finset.sum_filter]
  simp [board, Fintype.sum_sum_type,
    Fintype.sum_prod_type, label, var, Finset.sum_add_distrib]

theorem sum_row (i : I) :
    ∑ v ∈ S.board.cells (.inr (.inl i)), F v = ∑ d : Bool × Bool, F (row i d) := by
  unfold Board.cells
  rw [Finset.sum_filter]
  simp [board, Fintype.sum_sum_type,
    Fintype.sum_prod_type, label, row, Finset.sum_add_distrib]

theorem sum_last :
    ∑ v ∈ S.board.cells (.inr (.inr ())), F v = F (last true) + F (last false) := by
  unfold Board.cells
  rw [Finset.sum_filter]
  simp [board, Fintype.sum_sum_type, label, last]

end Sums

variable {A : Type*} [Ring A] [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    {F : Event X I → A} {S : Script X I}

theorem var_full (h : Perfect S.board F) (x : X) :
    F (var x true) + F (var x false) = 1 :=
  (S.sum_var F x).symm.trans (h.full _)

theorem row_full (h : Perfect S.board F) (i : I) :
    ∑ d : Bool × Bool, F (row i d) = 1 :=
  (S.sum_row F i).symm.trans (h.full _)

theorem last_full (h : Perfect S.board F) : F (last true) + F (last false) = 1 :=
  (S.sum_last F).symm.trans (h.full _)

theorem binary_action (h : Perfect S.board F) {x : X} {b : Bool} {v : Event X I}
    (he : S.Conflict (var x (!b)) v) :
    signOf (F (var x true)) * F v = pol b (F v) := by
  have hz := h.edge _ _ (S.edge he)
  cases b
  · exact sign_kill hz
  · apply sign_action
    have hh := congrArg (fun a => a * F v) (var_full h x)
    simp only [add_mul, one_mul, show F (var x false) * F v = 0 from hz, add_zero] at hh
    exact hh

theorem agree_on_rows (h : Perfect S.board F) {i : I} {a b : A}
    (he : ∀ d, a * F (row i d) = b * F (row i d)) : a = b := by
  calc
    a = a * ∑ d, F (row i d) := by rw [row_full h, mul_one]
    _ = b * ∑ d, F (row i d) := by simp only [Finset.mul_sum, he]
    _ = b := by rw [row_full h, mul_one]

theorem last_eq (h : Perfect S.board F) (b : Bool) :
    F (var (S.branch b) true) = F (last b) := by
  have hn := h.edge _ _ (S.edge (.reject b))
  have hp := h.edge _ _ (S.edge (.accept b))
  have eq := congrArg (fun a => a * F (last b)) (var_full h (S.branch b))
  simp only [add_mul, one_mul, hp, add_zero] at eq
  have hl : F (last b) + F (last (!b)) = 1 := by
    cases b
    · rw [add_comm]; exact last_full h
    · exact last_full h
  have eq' := congrArg (fun a => F (var (S.branch b) true) * a) hl
  simp only [mul_add, hn, add_zero, mul_one, eq] at eq'
  exact eq'.symm

/-- Decode a perfect assignment over any field in which two is a unit. -/
theorem decode [TwoUnit A] (h : Perfect S.board F) :
    ∃ Z : X → A, (∀ x, Z x * Z x = 1) ∧ (∀ i, Valid Z (S.gate i)) ∧
      pos (Z (S.branch true)) + pos (Z (S.branch false)) = 1 := by
  let Z := fun x => signOf (F (var x true))
  refine ⟨Z, fun x => sign_square (h.idem _), ?_, ?_⟩
  · intro i
    have hx (d) := binary_action h (.first i d)
    have hy (d) := binary_action h (.second i d)
    have hz (d) := binary_action h (.result i d)
    constructor
    · exact agree_on_rows h (i := i) fun d => commute_pol (hx d) (hy d)
    · exact agree_on_rows h (i := i) fun d =>
        (eval_on (hx d) (hy d) (S.gate i).rule).trans (hz d).symm
  · simp only [Z, pos_sign, last_eq h, last_full h]

end Script

end TreeRank
end

/-! # Packing the graph of a script with a controlled loss in the last cell -/

noncomputable section
namespace TreeRank
open Matrix
open scoped Matrix

universe u
variable {X I : Type} {A : Type*} [Ring A] [TwoUnit A]

/-- All local constraints are exact. Only completeness of the last cell is omitted. -/
structure Solution (S : Script X I) (Z : X → A) : Prop where
  sq : ∀ x, Z x * Z x = 1
  valid : ∀ i, Valid Z (S.gate i)
  disj : ∀ b, pos (Z (S.branch b)) * pos (Z (S.branch (!b))) = 0

structure SymSolution [StarRing A] (S : Script X I) (Z : X → A) : Prop
    extends Solution S Z where
  symm : ∀ x, star (Z x) = Z x

namespace Script

def assemble (S : Script X I) (Z : X → A) : Event X I → A
  | .inl (x,b) => bit (Z x) b
  | .inr (.inl (i,d)) => joint (Z (S.gate i).x) (Z (S.gate i).y) d
  | .inr (.inr b) => pos (Z (S.branch b))

variable {S : Script X I} {Z : X → A}

theorem assembled_idem (h : Solution S Z) (v : Event X I) :
    S.assemble Z v * S.assemble Z v = S.assemble Z v := by
  rcases v with ⟨x,b⟩ | (⟨i,d⟩ | b)
  · exact bit_idem (h.sq x) b
  · exact (joint_pair (h.sq _) (h.sq _) (h.valid i).1 d d).trans (ite_eq_left rfl)
  · exact pos_idem (h.sq _)

theorem assembled_cell (h : Solution S Z) {v w : Event X I} (he : label v = label w)
    (hn : v ≠ w) : S.assemble Z v * S.assemble Z w = 0 := by
  rcases v with ⟨x,b⟩ | (⟨i,d⟩ | b) <;> rcases w with ⟨y,c⟩ | (⟨j,e⟩ | c) <;>
    simp only [label, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at he
  · subst y
    exact bit_zero (h.sq x) (by intro ht; subst c; contradiction)
  · subst j
    exact (joint_pair (h.sq _) (h.sq _) (h.valid i).1 d e).trans
      (ite_eq_right (by intro ht; subst e; contradiction))
  · have hc : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    exact h.disj b

theorem assembled_conflict (h : Solution S Z) {v w : Event X I} (he : S.Conflict v w) :
    S.assemble Z v * S.assemble Z w = 0 := by
  cases he with
  | first i d => exact bit_excludes (joint_x (h.sq _) _ d)
  | second i d => exact bit_excludes (joint_y (h.sq _) (h.valid i).1 d)
  | result i d =>
    have hx := joint_x (h.sq (S.gate i).x) (Z (S.gate i).y) d
    have hy := joint_y (h.sq _) (h.valid i).1 d
    have hz := eval_on hx hy (S.gate i).rule
    rw [(h.valid i).2] at hz
    exact bit_excludes hz
  | accept b => exact bit_zero (h.sq _) (show false ≠ true by decide)
  | reject b => exact h.disj b

theorem assembled_star [StarRing A] (h : SymSolution S Z) (v : Event X I) :
    star (S.assemble Z v) = S.assemble Z v := by
  rcases v with ⟨x,b⟩ | (⟨i,d⟩ | b)
  · exact bit_star (h.symm x) b
  · exact joint_star (h.symm _) (h.symm _) (h.valid i).1 d
  · simp [assemble, pos_star, h.symm]

theorem assembled_packing [StarRing A] (h : SymSolution S Z) :
    Packing S.board.graph (S.assemble Z) := by
  refine ⟨assembled_idem h.toSolution, ?_⟩
  rintro v w (⟨he,hn⟩ | he | he)
  · exact assembled_cell h.toSolution he hn
  · exact assembled_conflict h.toSolution he
  · simpa only [star_mul, assembled_star h, star_zero] using
      congrArg star (assembled_conflict h.toSolution he)

variable [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]

theorem assembled_full_var (Z : X → A) (x : X) :
    ∑ v ∈ S.board.cells (.inl x), S.assemble Z v = 1 := by
  rw [S.sum_var, add_comm]
  exact bit_sum _

theorem assembled_full_row (Z : X → A) (i : I) :
    ∑ v ∈ S.board.cells (.inr (.inl i)), S.assemble Z v = 1 := by
  rw [S.sum_row]
  exact joint_full _ _

end Script

section Rank
variable {K : Type u} [Field K] {V J T : Type} [Fintype V] [Fintype J] [DecidableEq J]
    [Fintype T] [DecidableEq T]

theorem rank_cells {B : Board V J} {P : V → Mat K T} (h : Packing B.graph P) :
    (∑ v, (P v).rank) = ∑ j, (∑ v ∈ B.cells j, P v).rank := by
  have he (j : J) : (∑ v ∈ B.cells j, P v).rank = ∑ v ∈ B.cells j, (P v).rank :=
    rank_sum P _ (fun i _ => h.idem i) fun i hi k hk hik => h.edge i k
      (B.adjacent i k (((B.mem_cells j i).mp hi).trans ((B.mem_cells j k).mp hk).symm) hik)
  simp_rw [he]
  exact (Finset.sum_fiberwise Finset.univ B.label _).symm

variable [StarRing K] [NeZero (2 : K)] [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    {S : Script X I} {Z : X → Mat K T}

omit [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] in
theorem assemble_orth (h : SymSolution S Z) : OrthPacking S.board.graph (S.assemble Z) :=
  ⟨Script.assembled_packing h, Script.assembled_star h⟩

theorem assembled_rank (h : SymSolution S Z) {d : ℕ}
    (hd : (pos (Z (S.branch true)) + pos (Z (S.branch false))).rank + d = Fintype.card T) :
    (∑ v, (S.assemble Z v).rank) + d = Fintype.card (Cell X I) * Fintype.card T := by
  rw [rank_cells (B := S.board) (Script.assembled_packing h), Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp_rw [Script.assembled_full_var, Script.assembled_full_row]
  simp only [S.sum_last, Script.last, Script.assemble, rank_one,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Cell, Fintype.card_sum,
    Fintype.card_unit, add_mul, one_mul]
  omega

end Rank
end TreeRank
end
