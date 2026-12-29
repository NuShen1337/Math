import Statement.Inverse.Neutral.NeutralData

/-! # Comparison maps for one moving eigenvalue -/

noncomputable section
namespace BoundaryDomains.Clock

structure Curve where
  p : ℕ
  q : ℕ
  hq : 0 < q
  hp : q < p

namespace Curve

open Real

variable (L : Curve)

def b : ℝ := stepSize L.p
def a : ℝ := 1 - L.b
def c : ℝ := 2*L.b
def γ : ℝ := (L.p:ℝ)/L.q
def δ : ℝ := L.γ⁻¹
def m : ℝ := (1-L.δ)⁻¹

def arc (s : ℝ) := L.a*s^L.δ + L.b*s^2

def site (y : ℝ) := Function.invFunOn L.arc (Set.Icc 0 1) y

def slow (y : ℝ) := y - L.c * L.site y

def ratio (s : ℝ) := if s = 1 then L.γ else (1-s)/(1-s^L.δ)

def cap (y : ℝ) := min 1 ((y/L.a)^L.γ)

def excess (x : ℝ) := (7/5:ℝ)*L.b^2*x^2*(L.ratio x)^2

def fast (y : ℝ) := y - L.c * (L.cap y + L.excess (L.cap y))

def levelAt (j : ℕ) : ℝ := L.slow^[j] 1
def orderAt (j : ℕ) : ℝ := L.site (L.levelAt j)
def stepAt (j : ℕ) : ℝ := L.c * L.orderAt j

end Curve

end BoundaryDomains.Clock
