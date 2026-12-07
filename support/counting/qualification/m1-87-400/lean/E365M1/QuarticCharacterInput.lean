import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Squarefree.Basic

/-! The finite-field literature input in the normalization of the M1 sieve.
Using `ZMod.dft` fixes the additive character and includes frequency zero. -/
namespace E365M1

/-- Square-root bound for the complete sums of the quadratic character of a
squarefree polynomial of degree at most four, at every additive frequency. -/
def SquarefreeQuarticCharacterBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ (J : Polynomial (ZMod p)),
    Squarefree J → 0 < J.natDegree → J.natDegree ≤ 4 → ∀ k : ZMod p,
      ‖ZMod.dft (fun t : ZMod p => (quadraticChar (ZMod p) (J.eval t) : ℂ)) k‖ ≤
        C * Real.sqrt p

end E365M1
