import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

/-! The quadratic class-group input, indexed by distinct fundamental
field discriminants in each of the two signed ranges. -/
namespace E365M1
open Polynomial NumberField
open scoped BigOperators

noncomputable abbrev quadraticPolynomial (D : ℤ) : Polynomial ℚ := X ^ 2 - C (D : ℚ)

noncomputable def quadraticClassThreeCount (D : ℤ) (hD : Irreducible (quadraticPolynomial D)) : ℕ := by
  classical
  letI : Fact (Irreducible (quadraticPolynomial D)) := ⟨hD⟩
  exact (Finset.univ.filter fun a : ClassGroup (𝓞 (AdjoinRoot (quadraticPolynomial D))) =>
    a ^ 3 = 1).card

/-- The (O(Y)) upper-bound consequence of the two signed Davenport–Heilbronn averages. -/
def SignedQuadraticTorsionAverage : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ), 1 ≤ Y → ∀ (discriminants : Finset ℤ)
    (hirr : ∀ D ∈ discriminants, Irreducible (quadraticPolynomial D)),
    (∀ D ∈ discriminants, Int.IsFundamentalDiscr D ∧ |(D : ℝ)| ≤ Y) →
    ((∀ D ∈ discriminants, 0 < D) ∨ (∀ D ∈ discriminants, D < 0)) →
    (∑ D ∈ discriminants.attach, (quadraticClassThreeCount D.1 (hirr D.1 D.2) : ℝ)) ≤ C * Y

/-- Discriminant label of a squarefree radicand. The arithmetic label is
also defined at one, which is the split case in the mixed-fibre proof. -/
def quadraticDiscriminantLabel (m : ℤ) : ℤ := if m % 4 = 1 then m else 4*m

theorem quadratic_label_fundamental (m : ℤ) (hm : Squarefree m) :
    Int.IsFundamentalDiscr (quadraticDiscriminantLabel m) := by
  unfold quadraticDiscriminantLabel
  split_ifs with h
  · exact Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨h, hm⟩)
  · apply Int.isFundamentalDiscr_four_mul.mpr
    refine ⟨hm, ?_⟩
    have hn : m % 4 ≠ 0 := by
      intro e
      have hd : (4 : ℤ) ∣ m := Int.dvd_of_emod_eq_zero e
      have hunit : IsUnit (2 : ℤ) := hm 2 (by simpa using hd)
      norm_num [Int.isUnit_iff] at hunit
    omega

theorem quadratic_label_injective : Function.Injective quadraticDiscriminantLabel := by
  intro m n h
  unfold quadraticDiscriminantLabel at h
  by_cases hm : m % 4 = 1 <;> by_cases hn : n % 4 = 1 <;>
    simp only [hm, hn, ite_true, ite_false] at h <;> omega

end E365M1
