import Theoretical.Inverse.ClockLift.StrictLift

/-! # Termination and correctness of the rational selector -/

noncomputable section
namespace BoundaryDomains.Clock.Lift

open Filter Topology

variable {p q : ℕ} {a b y : ℚ}

theorem search (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hs : a+b = 1) (hy : 0 < y) (h1 : y ≤ 1) :
    y = 1 ∨ ∃ n, accepts p q a b y n = true := by
  rcases h1.eq_or_lt with he|hl
  · exact .inl he
  obtain ⟨r,hr⟩ := strictly_inside hp hq ha hb hs hy hl
  exact .inr ⟨Encodable.encode r,by simpa [accepts,candidate] using hr⟩

theorem select_spec (hb : 0 < b) (hs : a+b = 1)
    (h : y = 1 ∨ ∃ n, accepts p q a b y n = true) :
    let u := select p q a b y h
    0 < u.1 ∧ u.1 ≤ 1 ∧ 0 ≤ u.2 ∧ u.2 ≤ 1 ∧
      y = a*u.1^q+b*u.1^(2*p)*u.2 ∧ (y ≠ 1 → u.1 < 1 ∧ 0 < u.2 ∧ u.2 < 1) := by
  by_cases he : y = 1
  · simp [select,he,hs]
  have hn := Nat.find_spec (h.resolve_left he)
  let r := candidate (Nat.find (h.resolve_left he))
  have hi : 0 < r ∧ r < 1 ∧ a*r^q < y ∧ y < a*r^q+b*r^(2*p) :=
    decide_eq_true_eq.mp hn
  obtain ⟨hr,hu,hl,hh⟩ := hi
  have hd : 0 < b*r^(2*p) := by positivity
  have ht := div_pos (sub_pos.mpr hl) hd
  have ht' : (y-a*r^q)/(b*r^(2*p)) < 1 := (div_lt_one hd).mpr (by linarith)
  simp only [select,dite_eq_right he]
  exact ⟨hr,hu.le,ht.le,ht'.le,by rw [mul_div_cancel₀ _ hd.ne']; ring,fun _ => ⟨hu,ht,ht'⟩⟩

end BoundaryDomains.Clock.Lift
