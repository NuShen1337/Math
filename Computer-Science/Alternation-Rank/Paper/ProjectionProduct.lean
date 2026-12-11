import Theoretical.Machines.BitOracle.BitDigits
import Theoretical.Machines.BitOracle.BitWriterIterate

namespace NPOracle.ProjectionBucket

open BitEmit

def lowBits (n x : Nat) : List Bool := List.ofFn fun i : Fin n => x.testBit i.val

private def carry (a b : Nat) : Nat → Bool
  | 0 => false
  | i+1 => (a.testBit i && b.testBit i) || ((a.testBit i || b.testBit i) && carry a b i)

private theorem quotient (a b i : Nat) :
    (a+b) / 2^i = a / 2^i + b / 2^i + (carry a b i).toNat := by
  induction i with
  | zero => simp [carry]
  | succ i ih =>
    rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,ih]
    simp only [carry,Nat.testBit_eq_decide_div_mod_eq]
    cases carry a b i <;> by_cases h : a / 2^i % 2 = 1 <;>
      by_cases g : b / 2^i % 2 = 1 <;> simp [h,g] <;> omega

private theorem sum_digit (a b i : Nat) :
    Bool.xor (Bool.xor (a.testBit i) (b.testBit i)) (carry a b i) = (a+b).testBit i := by
  simp only [Nat.testBit_eq_decide_div_mod_eq,quotient]
  cases carry a b i <;> by_cases h : a / 2^i % 2 = 1 <;>
    by_cases g : b / 2^i % 2 = 1 <;> simp [h,g] <;> omega

variable {X : Type} {s : X → List Bool} {n a b : X → Nat}

theorem low_digit (ha : Writes s (fun x => lowBits (n x) (a x))) (i : ∀ x, Fin (n x))
    (hi : Counts s (fun x => (i x).val)) : Tests s (fun x => (a x).testBit (i x).val) :=
  Tests.digit (f := fun x j => (a x).testBit j.val) ha i hi

private theorem carry_writer (ha : Writes s (fun x => lowBits (n x) (a x)))
    (hb : Writes s (fun x => lowBits (n x) (b x))) (i : ∀ x, Fin (n x))
    (hi : Counts s (fun x => (i x).val)) : Tests s (fun x => carry (a x) (b x) (i x).val) := by
  refine Writes.countdown hi (fun x j => [carry (a x) (b x) j]) (Writes.fixed _ [false])
    ?_ (fun _ _ _ => le_rfl)
  intro u src left old
  let j := fun z : Rows (fun x => (i x).val) => (⟨z.2.val,z.2.isLt.trans (i z.1).isLt⟩ : Fin (n z.1))
  have idx : Counts u (fun z => (j z).val) :=
    (((hi.pull Sigma.fst src).sub left).sub (Counts.constant _ 1)).same
      fun z => by have h : z.2.val < (i z.1).val := z.2.isLt; simp only [j]; omega
  have l := low_digit (ha.pull Sigma.fst src) j idx
  have r := low_digit (hb.pull Sigma.fst src) j idx
  exact (l.and r).or ((l.or r).and old)

theorem sum_writer (hn : Counts s n) (ha : Writes s (fun x => lowBits (n x) (a x)))
    (hb : Writes s (fun x => lowBits (n x) (b x))) :
    Writes s (fun x => lowBits (n x) (a x + b x)) := by
  unfold lowBits
  apply Writes.digits hn
  have col := Counts.column s n
  have l := low_digit (ha.row n) (fun z => z.2) col
  have r := low_digit (hb.row n) (fun z => z.2) col
  have c := carry_writer (ha.row n) (hb.row n) (fun z => z.2) col
  exact ((l.xor r).xor c).same fun _ => sum_digit _ _ _

theorem zero_writer (hn : Counts s n) : Writes s (fun x => lowBits (n x) 0) := by
  unfold lowBits
  apply Writes.digits hn
  exact (show Tests (rowInput s n) (fun _ => false) from Writes.fixed _ [false]).same
    fun _ => by simp

private theorem reduce_bits (n a b : Nat) :
    lowBits n (a % 2^n * b) = lowBits n (a*b) := by
  have eq (x : Nat) : lowBits n (x % 2^n) = lowBits n x := by
    unfold lowBits
    congr 1
    funext i
    simp [i.isLt]
  rw [← eq (a % 2^n * b),Nat.mod_mul_mod,eq]

private theorem horner (a b i : Nat) :
    a / 2^(i+1) * b + a / 2^(i+1) * b + (if a.testBit i then b else 0) = a / 2^i * b := by
  rw [pow_succ,← Nat.div_div_eq_div_mul,Nat.testBit_eq_decide_div_mod_eq]
  have h : a / 2^i / 2 + a / 2^i / 2 + (if a / 2^i % 2 = 1 then 1 else 0) = a / 2^i := by
    split <;> omega
  simpa only [Nat.add_mul,ite_mul,one_mul,zero_mul,decide_eq_true_eq] using congrArg (· * b) h

/-- Horner evaluation from the most significant retained bit. Each intermediate
product occupies exactly the requested number of low bits. -/
theorem product_writer (hn : Counts s n) (ha : Writes s (fun x => lowBits (n x) (a x)))
    (hb : Writes s (fun x => lowBits (n x) (b x))) :
    Writes s (fun x => lowBits (n x) (a x * b x)) := by
  let v := fun x j => lowBits (n x) (a x % 2^(n x) / 2^(n x - j) * b x)
  have start : Writes s (fun x => v x 0) := by
    refine (zero_writer hn).eq fun x => ?_
    simp [v,Nat.div_eq_of_lt (Nat.mod_lt (a x) (by positivity : 0 < 2^(n x)))]
  suffices Writes s (fun x => v x (n x)) from this.eq fun x => by simp [v,reduce_bits]
  refine Writes.countdown hn v start ?_ (fun _ _ _ => by simp [v,lowBits])
  intro u src left old
  let i := fun z : Rows n => (⟨n z.1 - (z.2.val+1),by have := z.2.isLt; omega⟩ : Fin (n z.1))
  have len := hn.pull Sigma.fst src
  have bit := low_digit (ha.pull Sigma.fst src) i left
  have term : Writes u (fun z => lowBits (n z.1) (if (a z.1).testBit (i z).val then b z.1 else 0)) :=
    (Writes.branch bit (hb.pull Sigma.fst src) (zero_writer len)).eq fun z => by split <;> rfl
  have dbl := sum_writer len old old
  refine (sum_writer len dbl term).eq fun z => ?_
  have e : n z.1 - z.2.val = (i z).val + 1 := by have := z.2.isLt; simp only [i]; omega
  have h := horner (a z.1 % 2^(n z.1)) (b z.1) (i z).val
  simp only [Nat.testBit_mod_two_pow,decide_eq_true (i z).isLt,Bool.true_and] at h
  unfold v
  rw [e,h]

end NPOracle.ProjectionBucket
