import Theoretical.Tiling.TilingBoundaryInteriorModel
import Theoretical.Tiling.TilingBoundary

namespace NPOracle.GridTiling.Boundary

variable {α : Type} {n : Nat} {R : Rules α}

private theorem endpoint (i : Fin n) (h : i.val = 0 ∨ i.val + 1 = n) :
    position i = .first ∨ position i = .last := by
  by_cases h₀ : i.val = 0
  · exact .inl (by simp [position, h₀])
  · exact .inr (by simp [position, h₀, h.resolve_left h₀])

private theorem next_positions (hn : 2 < n) {i j : Fin n} (edge : i.val + 1 = j.val) :
    (∃ b, position i = .first ∧ position j = .middle b ∧ b.val.val = 1) ∨
    (∃ a b, position i = .middle a ∧ position j = .middle b ∧ a.val.val + 1 = b.val.val) ∨
    (∃ a, position i = .middle a ∧ position j = .last ∧ a.val.val + 2 = n) := by
  have hilt := i.isLt
  have hjlt := j.isLt
  have hj₀ : j.val ≠ 0 := by omega
  have hi₁ : i.val + 1 ≠ n := by omega
  by_cases hi₀ : i.val = 0
  · have hj₁ : j.val + 1 ≠ n := by omega
    have hjFirst : j.val = 1 := by omega
    exact .inl ⟨⟨j, by constructor <;> omega⟩,
      by simp [position, hi₀], by simp [position, hj₀, hj₁], hjFirst⟩
  · let a : Interior n := ⟨i, by constructor <;> omega⟩
    have ha : position i = .middle a := by simp [position, hi₀, hi₁, a]
    by_cases hj₁ : j.val + 1 = n
    · exact .inr (.inr ⟨a, ha, by simp [position, hj₀, hj₁], by dsimp [a]; omega⟩)
    · exact .inr (.inl ⟨a, ⟨j, by constructor <;> omega⟩, ha, by simp [position, hj₀, hj₁], edge⟩)

theorem framed_valid {t : Interior n → Interior n → α} (ok : InteriorValid R t) (hn : 2 < n) :
    Valid R (framed t) := by
  constructor
  · intro i j hi hj
    rcases endpoint i hi with hi | hi <;> rcases endpoint j hj with hj | hj <;> simp [framed, hi, hj]
  · intro i j k edge
    rcases next_positions hn edge with ⟨b, hj, hk, hb⟩ | ⟨a, b, hj, hk, hab⟩ | ⟨a, hj, hk, ha⟩
    · cases hi : position i <;> simp [framed, hi, hj, hk, horizontal]
      exact ok.west _ b hb
    · cases hi : position i <;> simp [framed, hi, hj, hk, horizontal]
      exact ok.row _ a b hab
    · cases hi : position i <;> simp [framed, hi, hj, hk, horizontal]
      exact ok.east _ a ha
  · intro i j k edge
    rcases next_positions hn edge with ⟨b, hi, hj, hb⟩ | ⟨a, b, hi, hj, hab⟩ | ⟨a, hi, hj, ha⟩
    · cases hk : position k <;> simp [framed, hi, hj, hk, vertical]
      exact ok.north b _ hb
    · cases hk : position k <;> simp [framed, hi, hj, hk, vertical]
      exact ok.column a b _ hab
    · cases hk : position k <;> simp [framed, hi, hj, hk, vertical]
      exact ok.south a _ ha

theorem extract_interior {t : Fin n → Fin n → Tile α} (ok : Valid R t) (hn : 2 < n) :
    ∃ inner : Interior n → Interior n → α, InteriorValid R inner ∧
      ∀ i j, t i.val j.val = .interior (inner i j) := by
  obtain ⟨north, south, west, east, inside⟩ := forced_boundary ok (by omega)
  have each (i j : Interior n) := inside i.val j.val i.property j.property
  choose inner eq using each
  refine ⟨inner, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, eq⟩
  · intro i j k edge
    simpa [eq i j, eq i k, horizontal] using ok.row i.val j.val k.val edge
  · intro i j k edge
    simpa [eq i k, eq j k, vertical] using ok.column i.val j.val k.val edge
  · intro i j hi
    let first : Fin n := ⟨0, by omega⟩
    have adj := ok.column first i.val j.val (by simpa [first] using hi.symm)
    simpa [north first j.val rfl j.property, eq i j, vertical] using adj
  · intro i j hi
    let last : Fin n := ⟨n - 1, by omega⟩
    have adj := ok.column i.val last j.val (by dsimp [last]; omega)
    simpa [south last j.val (by dsimp [last]; omega) j.property, eq i j, vertical] using adj
  · intro i j hj
    let first : Fin n := ⟨0, by omega⟩
    have adj := ok.row i.val first j.val (by simpa [first] using hj.symm)
    simpa [west i.val first i.property rfl, eq i j, horizontal] using adj
  · intro i j hj
    let last : Fin n := ⟨n - 1, by omega⟩
    have adj := ok.row i.val j.val last (by dsimp [last]; omega)
    simpa [east i.val last i.property (by dsimp [last]; omega), eq i j, horizontal] using adj

/-- Table 2 of Gottesman and Irani reduces the framed square to the interior
adjacency rules and the four tests on the corresponding sides. -/
theorem interior_language [Fintype α] (R : Rules α) (n : Nat) (hn : 2 < n)
    (code : Tile α ≃ Fin (Fintype.card (Tile α))) :
    FullTiling (input R n code).grid ↔ ∃ inner : Interior n → Interior n → α, InteriorValid R inner := by
  rw [language]
  constructor
  · rintro ⟨_, t⟩
    obtain ⟨inner, valid, _⟩ := extract_interior t hn
    exact ⟨inner, valid⟩
  · rintro ⟨inner, valid⟩
    exact ⟨framed inner, framed_valid valid hn⟩

end NPOracle.GridTiling.Boundary
