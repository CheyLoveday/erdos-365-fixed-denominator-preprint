import E365M1.Targets
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Dual soundness and the terminal scalar margins from M1.07–08. -/

namespace E365M1
open scoped BigOperators
noncomputable section

theorem weakDual {Row Col : Type} [Fintype Row] [Fintype Col]
    (A : Row → Col → ℝ) (b y : Row → ℝ) (c x : Col → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ i, 0 ≤ y i)
    (hrows : ∀ i, (∑ j, A i j * x j) ≤ b i)
    (hcols : ∀ j, c j ≤ ∑ i, y i * A i j) :
    (∑ j, c j * x j) ≤ ∑ i, y i * b i := by
  calc
    (∑ j, c j * x j) ≤ ∑ j, (∑ i, y i * A i j) * x j :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hcols j) (hx j))
    _ = ∑ i, y i * (∑ j, A i j * x j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ ≤ ∑ i, y i * b i :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hrows i) (hy i))

/-- One exact dual excludes limiting root mass one when its right side has a
strict gap. Row error is retained as a parameter with its exact weighted cost. -/
theorem root_mass_lt_one {Row Col : Type} [Fintype Row] [Fintype Col]
    (A : Row → Col → ℝ) (b y : Row → ℝ) (c x : Col → ℝ) (δ margin : ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ i, 0 ≤ y i)
    (hrows : ∀ i, (∑ j, A i j * x j) ≤ b i + δ)
    (hcols : ∀ j, c j ≤ ∑ i, y i * A i j)
    (hgap : (∑ i, y i * b i) ≤ 1 - margin)
    (hδ : δ * (∑ i, y i) < margin) :
    (∑ j, c j * x j) < 1 := by
  have hw := weakDual A (fun i => b i + δ) y c x hx hy hrows hcols
  have he : (∑ i, y i * (b i + δ)) = (∑ i, y i * b i) + δ * (∑ i, y i) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm δ]
  rw [he] at hw
  linarith

/-- Clear the selected rational LP dual's common denominator. This is the
integer-scaled admissibility rule used by the finite M1 certificates. -/
theorem scaled_root_mass_lt_one {Row Col : Type} [Fintype Row] [Fintype Col]
    (A : Row → Col → ℤ) (b : Row → ℤ) (y : Row → ℕ) (c : Col → ℤ)
    (denominator : ℕ) (hd : 0 < denominator) (x : Col → ℝ) (δ : ℝ)
    (hx : ∀ j, 0 ≤ x j)
    (hrows : ∀ i, (∑ j, (A i j : ℝ) * x j) ≤ (b i : ℝ) / 100000 + δ)
    (hcols : ∀ j, (denominator : ℤ) * c j ≤ ∑ i, (y i : ℤ) * A i j)
    (hgap : 8 * (∑ i, (y i : ℤ) * b i) ≤ 779985 * (denominator : ℤ))
    (hδ : δ * (∑ i, (y i : ℝ)) < (denominator : ℝ) * (4003 / 160000)) :
    (∑ j, (c j : ℝ) * x j) < 1 := by
  have hcols' (j : Col) :
      (denominator : ℝ) * (c j : ℝ) ≤ ∑ i, (y i : ℝ) * (A i j : ℝ) := by
    exact_mod_cast hcols j
  have hy (i : Row) : 0 ≤ (y i : ℝ) := by positivity
  have hw := weakDual (fun i j => (A i j : ℝ)) (fun i => (b i : ℝ) / 100000 + δ)
    (fun i => (y i : ℝ)) (fun j => (denominator : ℝ) * (c j : ℝ)) x hx hy hrows hcols'
  have hleft :
      (∑ j, (denominator : ℝ) * (c j : ℝ) * x j) =
      (denominator : ℝ) * (∑ j, (c j : ℝ) * x j) := by
    simp_rw [mul_assoc, Finset.mul_sum]
  have hright :
      (∑ i, (y i : ℝ) * ((b i : ℝ) / 100000 + δ)) =
      (∑ i, (y i : ℝ) * (b i : ℝ)) / 100000 + δ * (∑ i, (y i : ℝ)) := by
    simp_rw [mul_add, Finset.sum_add_distrib, div_eq_mul_inv, ← mul_assoc,
      Finset.sum_mul, Finset.mul_sum, mul_comm δ]
  have hgap' : 8 * (∑ i, (y i : ℝ) * (b i : ℝ)) ≤ 779985 * (denominator : ℝ) := by
    exact_mod_cast hgap
  rw [hleft, hright] at hw
  have hlt : (denominator : ℝ) * (∑ j, (c j : ℝ) * x j) < (denominator : ℝ) * 1 := by
    linarith
  exact lt_of_mul_lt_mul_left hlt (by positivity)

theorem cubic_mass_lt_one (t₁ t₂ t₃ : ℝ)
    (h₁ : t₁ ≤ 4087 / 20000) (h₂ : t₂ ≤ 2 * (1409 / 10000) / 3) (h₃ : t₃ ≤ 0) :
    3 * (t₁ + t₂ + t₃) ≤ 17897 / 20000 ∧ 3 * (t₁ + t₂ + t₃) < 1 := by
  constructor <;> linarith

theorem quartic_mass_lt_one (t₁ t₂ t₃ t₄ : ℝ)
    (h₁ : t₁ ≤ 4087 / 20000) (h₂ : t₂ ≤ (1409 / 10000) / 3)
    (h₃ : t₃ ≤ 0) (h₄ : t₄ ≤ 0) :
    3 * (t₁ + t₂ + t₃ + t₄) ≤ 15079 / 20000 ∧ 3 * (t₁ + t₂ + t₃ + t₄) < 1 := by
  constructor <;> linarith

theorem root_window_budget :
    (194823 / 896000 : ℝ) < exponent ∧
    (333 / 1400 : ℝ) - 2039 / 100000 = 152227 / 700000 ∧
    (152227 / 700000 : ℝ) < exponent := by
  norm_num [exponent]

end
end E365M1
