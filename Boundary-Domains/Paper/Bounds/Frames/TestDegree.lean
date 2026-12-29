import Paper.Bounds.Frames.ExactFrames

/-! # From the exact constraint counts to width and degree bounds -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {d m n q : ℕ} {A B H : Block K d d}
variable {V : Type} {r : V → ℕ} {T : Finset (V × V)}

variable [Fintype V] {w Δ : ℕ}

theorem count_endpoints [DecidableEq V]
    (h : ∀ v : V, (T.filter (fun a => a.1 = v)).card +
      (T.filter (fun a => a.2 = v)).card ≤ Δ) :
    2*T.card ≤ Fintype.card V * Δ := by
  have hc (f : V × V → V) : (∑ v : V, (T.filter (fun a => f a = v)).card) = T.card := by
    calc
      _ = ∑ v : V, ∑ a ∈ T, if f a = v then (1:ℕ) else 0 := by
        simp only [Finset.sum_boole,Nat.cast_id]
      _ = T.card := by
        rw [Finset.sum_comm]
        simp
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib,hc Prod.fst,hc Prod.snd,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,← two_mul] at hi
  exact hi

theorem block_bounds (hw : ∀ v : V, r v ≤ w) (T : Finset (V × V)) :
    (∑ v, r v * (r v+1) / 2) ≤ Fintype.card V * w^2 ∧
    (∑ v, (r v)^2) ≤ Fintype.card V * w^2 ∧
    (∑ a ∈ T, r a.1 * r a.2) ≤ T.card * w^2 := by
  have hd (v) : r v * (r v+1) / 2 ≤ w^2 := by
    have hl : r v ≤ (r v)^2 := Nat.le_self_pow (by decide) _
    have hu := Nat.pow_le_pow_left (hw v) 2
    rw [Nat.mul_add,mul_one,← sq]
    omega
  have he (a : V × V) : r a.1 * r a.2 ≤ w^2 := by
    rw [sq]
    exact Nat.mul_le_mul (hw _) (hw _)
  refine ⟨?_,?_,?_⟩
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun v _ => hd v)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun v _ => Nat.pow_le_pow_left (hw v) 2)
  · simpa using Finset.sum_le_sum (s := T) (fun a _ => he a)

theorem uniform_real [DecidableEq V] (X : Frames ℝ d r) (hx : Ortho X)
    (hw : ∀ v : V, r v ≤ w)
    (h : ∀ v : V, (T.filter (fun a => a.1 = v)).card +
      (T.filter (fun a => a.2 = v)).card ≤ Δ) :
    ∃ (m : ℕ) (Y : Frames ℝ m r), Ortho Y ∧ (∀ a ∈ T, cross Y a = cross X a) ∧
      m^2 ≤ Fintype.card V * (Δ+2)*w^2 := by
  obtain ⟨m,Y,hY,he,hm⟩ := real_frames T X hx
  obtain ⟨h₁,_,h₂⟩ := block_bounds hw T
  refine ⟨m,Y,hY,he,?_⟩
  have hc := Nat.mul_le_mul_right (w^2) (count_endpoints h)
  nlinarith

theorem uniform_complex [DecidableEq V] (X : Frames ℂ d r) (hx : Ortho X)
    (hw : ∀ v : V, r v ≤ w)
    (h : ∀ v : V, (T.filter (fun a => a.1 = v)).card +
      (T.filter (fun a => a.2 = v)).card ≤ Δ) :
    ∃ (m : ℕ) (Y : Frames ℂ m r), Ortho Y ∧ (∀ a ∈ T, cross Y a = cross X a) ∧
      m^2 ≤ Fintype.card V * (Δ+1)*w^2 := by
  obtain ⟨m,Y,hY,he,hm⟩ := complex_frames T X hx
  obtain ⟨_,h₁,h₂⟩ := block_bounds hw T
  refine ⟨m,Y,hY,he,?_⟩
  have hc := Nat.mul_le_mul_right (w^2) (count_endpoints h)
  nlinarith

end BoundaryDomains.Bounds.Reduction
