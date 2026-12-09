import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Basic

open Polynomial

/-- Coefficients in ℤ[t,s,s⁻¹], with t the inner polynomial variable. -/
abbrev Cigler31.Coeff := LaurentPolynomial (Polynomial ℤ)

noncomputable def Cigler31.horizontal : Cigler31.Coeff := LaurentPolynomial.C X

/-- The Laurent monomial sᵃ, for positive, zero, and negative exponents. -/
noncomputable def Cigler31.downPower (a : ℤ) : Cigler31.Coeff := LaurentPolynomial.T a

/-- Equation (3.1) at nonnegative heights. The first summand is absent at height zero. -/
noncomputable def Cigler31.motzkin : ℕ → ℕ → Cigler31.Coeff
  | 0, k => if k = 0 then 1 else 0
  | n + 1, 0 => horizontal * motzkin n 0 + downPower 1 * motzkin n 1
  | n + 1, k + 1 =>
      motzkin n k + horizontal * motzkin n (k + 1) + downPower 1 * motzkin n (k + 2)

/-- Equation (3.5). The empty determinant gives Sₘ⁽ᵏ⁾(0,t,s) = 1. -/
noncomputable def Cigler31.normalized (k m n : ℕ) : Cigler31.Coeff :=
  downPower (-((n.choose 2 : ℕ) : ℤ)) *
    (Matrix.of fun i j : Fin n => motzkin (m + i.val + j.val) k).det

/-- Equation (3.8), in the equivalent recurrence L₀ = 2, L₁ = t, Lᵣ₊₂ = tLᵣ₊₁ − sLᵣ. -/
noncomputable def Cigler31.lucas : ℕ → Cigler31.Coeff
  | 0 => 2
  | 1 => horizontal
  | r + 2 => horizontal * lucas (r + 1) - downPower 1 * lucas r

/-- Both branches of (3.9), evaluated at y. -/
noncomputable def Cigler31.factor (k r : ℕ) (y : Polynomial Cigler31.Coeff) :
    Polynomial Cigler31.Coeff :=
  let invSignWeight : Cigler31.Coeff :=
    (-1) ^ (k + 1).choose 2 * downPower (-(((k + 1).choose 2 : ℕ) : ℤ))
  if r = 0 then 1 - C invSignWeight * y ^ (k + 1)
  else
    1 - C (invSignWeight * lucas r) * y ^ (k + 1) +
      C (downPower ((r : ℤ) - (k : ℤ) * (k + 1))) * y ^ (2 * (k + 1))

/-- The full prescribed denominator in (3.10). -/
noncomputable def Cigler31.denominator (k m : ℕ) : Polynomial Cigler31.Coeff :=
  ∏ j ∈ Finset.range (m / 2 + 1),
    factor k ((k + 1) * (m - 2 * j)) (C (downPower (j : ℤ)) * X) ^ (1 + j * (m - j))

/-- Cigler's Conjecture 3.1, equation (3.10) and its exact numerator degree. -/
def wishpool_target_prop : Prop :=
  ∀ k m : ℕ, ∃ U : Polynomial Cigler31.Coeff,
    (U : PowerSeries Cigler31.Coeff) =
      (Cigler31.denominator k m : PowerSeries Cigler31.Coeff) *
        PowerSeries.mk (Cigler31.normalized k m) ∧
    U.natDegree = (m + 1).choose 3 + k * (m.choose 1 + m.choose 2 + m.choose 3)
