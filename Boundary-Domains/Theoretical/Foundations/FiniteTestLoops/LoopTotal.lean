import Theoretical.Foundations.FiniteTestLoops.LoopCharges

/-! # A polynomial time bound for every program in the bounded-sum language -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type}

open Polynomial

theorem Code.runtime (c : Code) :
    ∃ p : Polynomial ℕ, ∀ (s : Tape) (m : ℕ), s.mass ≤ m → c.work s ≤ p.eval m := by
  induction c with
  | literal n =>
    exact ⟨C (n+1),fun _ _ _ => by rw [work,eval_C]⟩
  | length =>
    exact ⟨X+C 1,fun _ _ h => by rw [work,eval_add,eval_X,eval_C]; omega⟩
  | slot i =>
    exact ⟨X+C i+C 1,fun _ _ h => by rw [work,eval_add,eval_add,eval_X,eval_C,eval_C]; omega⟩
  | read i ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p+X+C 1,fun s m h => ?_⟩
    simp only [work,eval_add,eval_X,eval_C]
    exact Nat.succ_le_succ (Nat.add_le_add (hp s m h) h)
  | gate o a b ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    refine ⟨(p+q+C 1)^3,fun s m h => ?_⟩
    simp only [work,eval_pow,eval_add,eval_C]
    exact Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.add_le_add (hp s m h) (hq s m h))) _
  | total n a hn ha =>
    obtain ⟨p,hp⟩ := hn
    obtain ⟨q,hq⟩ := ha
    refine ⟨(p+X+C 1+p*(q.comp (X+p+C 1)))^3,fun s m h => ?_⟩
    have hw := hp s m h
    have hv := (n.eval_le_work s).trans hw
    have he (i : ℕ) (hi : i ∈ Finset.range (n.eval s)) :
        a.work (s.push i) ≤ q.eval (m+p.eval m+1) := by
      rw [Finset.mem_range] at hi
      apply hq
      rw [Tape.push_mass]
      omega
    have hu := Finset.sum_le_sum he
    rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at hu
    simp only [work,eval_pow,eval_add,eval_mul,eval_X,eval_C,eval_comp]
    exact Nat.pow_le_pow_left (Nat.add_le_add (Nat.succ_le_succ (Nat.add_le_add hw h))
      (hu.trans (Nat.mul_le_mul_right _ hv))) _
  | carry n b z t hn hb hz ht =>
    obtain ⟨p,hp⟩ := hn
    obtain ⟨q,hq⟩ := hb
    obtain ⟨r,hr⟩ := hz
    obtain ⟨u,hu⟩ := ht
    refine ⟨(p+q+r+X+C 1+
      p*((q+C 1)*(u.comp (X+p+C 1+q+C 1))))^3,fun s m h => ?_⟩
    have hw := hp s m h
    have hv := hq s m h
    have hy := (n.eval_le_work s).trans hw
    have hx := (b.eval_le_work s).trans hv
    have he (i : ℕ) (hi : i ∈ Finset.range (n.eval s)) :
        (∑ j ∈ Finset.range (b.eval s+1), t.work ((s.push i).push j)) ≤
        (q.eval m+1)*u.eval (m+p.eval m+1+q.eval m+1) := by
      have hj (j : ℕ) (hj : j ∈ Finset.range (b.eval s+1)) :
          t.work ((s.push i).push j) ≤ u.eval (m+p.eval m+1+q.eval m+1) := by
        rw [Finset.mem_range] at hi hj
        apply hu
        rw [Tape.push_mass,Tape.push_mass]
        omega
      have hi' := Finset.sum_le_sum hj
      rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at hi'
      exact hi'.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hx))
    have ha := Finset.sum_le_sum he
    rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at ha
    simp only [work,eval_pow,eval_add,eval_mul,eval_X,eval_C,eval_comp]
    apply Nat.pow_le_pow_left
    exact Nat.add_le_add (Nat.succ_le_succ
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hw hv) (hr s m h)) h))
      (ha.trans (Nat.mul_le_mul_right _ hy))

theorem Printer.runtime (P : Printer) :
    ∃ p : Polynomial ℕ, ∀ w, P.work w ≤ p.eval w.length := by
  obtain ⟨p,hp⟩ := Code.runtime (.total P.width P.mark)
  exact ⟨p,fun w => hp (initial w) w.length (by simp [initial,Tape.mass])⟩

end BoundaryDomains.Bounded
