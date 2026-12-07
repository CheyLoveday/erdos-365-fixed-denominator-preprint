import E365M1.BranchGeometry
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! A weighted Taylor jet of the actual bivariate polynomial survives one
of the integer substitutions `z = -j * ξ^6`. -/
namespace E365M1
open Polynomial
open scoped BigOperators

section
variable {K : Type*} [Field K] [CharZero K]

/-- The coefficient of degree `k` after the order-six substitution, viewed
as a polynomial in the scalar multiplying `ξ^6`. -/
noncomputable def tiltCoefficient (P : Polynomial (Polynomial K)) (q k : ℕ) : Polynomial K :=
  ∑ b ∈ Finset.range (q + 1), monomial b (if 6*b ≤ k then (P.coeff b).coeff (k-6*b) else 0)

theorem tilt_coefficient_eval (P : Polynomial (Polynomial K)) (q k : ℕ)
    (hP : P.natDegree ≤ q) (c : K) :
    (P.eval (C c * X ^ 6)).coeff k = (tiltCoefficient P q k).eval c := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), finsetSum_coeff,
    tiltCoefficient, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [eval_monomial, mul_pow, ← C_pow, ← pow_mul, ← mul_assoc,
    coeff_mul_X_pow', coeff_mul_C]
  split_ifs <;> simp_all

private theorem tiltCoefficient_natDegree (P : Polynomial (Polynomial K)) (q k : ℕ) :
    (tiltCoefficient P q k).natDegree ≤ q := by
  unfold tiltCoefficient
  apply natDegree_sum_le_of_forall_le
  intro b hb
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
  exact (natDegree_monomial_le _).trans h

private theorem tiltCoefficient_slot (P : Polynomial (Polynomial K)) (q a b : ℕ)
    (hb : b ≤ q) : (tiltCoefficient P q (a + 6*b)).coeff b = (P.coeff b).coeff a := by
  unfold tiltCoefficient
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem b (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))]
  · have h : 6*b ≤ a + 6*b := by omega
    simp [coeff_monomial, h]
  · intro j _ hj
    simp [coeff_monomial, hj]

/-- A nonzero jet at weight `a+6*b` forces some prescribed tilt to have a
nonzero restriction at that order, without imposing a simple root. -/
theorem exists_tilt_of_weighted_jet (P : Polynomial (Polynomial K)) (q a b : ℕ)
    (hP : P.natDegree ≤ q) (hb : b ≤ q) (hjet : (P.coeff b).coeff a ≠ 0) :
    ∃ j : Fin (q+1), ((P.eval (C (-(j.val : K)) * X^6))).coeff (a+6*b) ≠ 0 := by
  let R := tiltCoefficient P q (a+6*b)
  have hR : R ≠ 0 := by
    intro hz
    have hc := tiltCoefficient_slot P q a b hb
    change R.coeff b = (P.coeff b).coeff a at hc
    exact hjet (by rw [← hc, hz, coeff_zero])
  obtain ⟨j, hj⟩ := finite_tilt_selection q R hR (tiltCoefficient_natDegree P q _)
  refine ⟨j, ?_⟩
  rw [tilt_coefficient_eval P q _ hP]
  exact hj

/-- The multiplicity of the seed root is bounded by the selected jet weight. -/
def BoundedTiltMultiplicity : Prop :=
  ∀ (P : Polynomial (Polynomial K)) (q cutoff : ℕ),
    P.natDegree ≤ q →
    (∃ a b : ℕ, b ≤ q ∧ a+6*b ≤ cutoff ∧ (P.coeff b).coeff a ≠ 0) →
    ∃ j : Fin (q+1), let tilted := P.eval (C (-(j.val : K)) * X^6)
      tilted ≠ 0 ∧ tilted.natTrailingDegree ≤ cutoff

theorem exists_tilt_of_bounded_weight : BoundedTiltMultiplicity (K := K) := by
  intro P q cutoff hP hjet
  obtain ⟨a,b,hb,hWeight,hcoef⟩ := hjet
  obtain ⟨j,hj⟩ := exists_tilt_of_weighted_jet P q a b hP hb hcoef
  exact ⟨j, fun he => hj (by rw [he, coeff_zero]), (natTrailingDegree_le_of_ne_zero hj).trans hWeight⟩

end
end E365M1
