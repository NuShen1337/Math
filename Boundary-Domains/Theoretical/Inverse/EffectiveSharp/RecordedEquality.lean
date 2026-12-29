import Statement.Inverse.EffectiveSharp.RecordedPorts

/-! # The written contacts name the original vertices -/

namespace BoundaryDomains.Compiler.SharpCode

variable {V J : Type} (L : J → Row V) [D : DecidableEq (Core L × Bool)]

theorem tests_eq : tests L = setup L := by
  rw [Subsingleton.elim D (Classical.typeDecidableEq _)]
  rfl

theorem name_eq (B : ℕ) : name L B = sharpName L B := by
  funext x
  rcases x with ⟨i,y,s⟩|⟨j,a⟩ <;> rfl

end BoundaryDomains.Compiler.SharpCode
