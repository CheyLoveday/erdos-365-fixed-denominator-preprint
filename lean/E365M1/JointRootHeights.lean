import E365M1.RootGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-! Use the same normalized distances and scaled Mahler measure throughout
the root inequalities. -/
namespace E365M1
open Polynomial
open scoped BigOperators
noncomputable section

def normalizedRootSeparation (a b : ℂ) : ℝ :=
  ‖a-b‖ / (max 1 ‖a‖ * max 1 ‖b‖)

theorem normalized_root_separation_le (w a b : ℂ) :
    normalizedRootSeparation a b ≤ 2 * max (cappedRootDistance w a) (cappedRootDistance w b) := by
  let A : ℝ := max 1 ‖a‖
  let B : ℝ := max 1 ‖b‖
  have hA : 1 ≤ A := le_max_left _ _
  have hB : 1 ≤ B := le_max_left _ _
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hab : 0 < A*B := mul_pos hApos hBpos
  have ha : A ≤ A*B := le_mul_of_one_le_right hApos.le hB
  have hb : B ≤ A*B := le_mul_of_one_le_left hBpos.le hA
  have hbasic : normalizedRootSeparation a b ≤ 2 := by
    change ‖a-b‖ / (A*B) ≤ 2
    apply (div_le_iff₀ hab).mpr
    calc
      _ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
      _ ≤ A+B := add_le_add (le_max_right _ _) (le_max_right _ _)
      _ ≤ _ := by linarith
  by_cases h₁ : 1 ≤ ‖w-a‖/A
  · have h : 1 ≤ max (cappedRootDistance w a) (cappedRootDistance w b) := by
      have hx : cappedRootDistance w a = 1 := min_eq_left h₁
      rw [← hx]
      exact le_max_left _ _
    exact hbasic.trans (by linarith)
  by_cases h₂ : 1 ≤ ‖w-b‖/B
  · have h : 1 ≤ max (cappedRootDistance w a) (cappedRootDistance w b) := by
      have hx : cappedRootDistance w b = 1 := min_eq_left h₂
      rw [← hx]
      exact le_max_right _ _
    exact hbasic.trans (by linarith)
  have hsep : ‖a-b‖ ≤ ‖w-a‖ + ‖w-b‖ := by
    have h := norm_sub_le (w-b) (w-a)
    rw [show (w-b)-(w-a)=a-b by ring, add_comm] at h
    exact h
  change ‖a-b‖ / (A*B) ≤ 2 * max (min 1 (‖w-a‖/A)) (min 1 (‖w-b‖/B))
  rw [min_eq_right (le_of_not_ge h₁), min_eq_right (le_of_not_ge h₂)]
  calc
    _ ≤ (‖w-a‖ + ‖w-b‖)/(A*B) := div_le_div_of_nonneg_right hsep hab.le
    _ ≤ ‖w-a‖/A + ‖w-b‖/B := by
      rw [add_div]
      exact add_le_add (div_le_div_of_nonneg_left (norm_nonneg _) hApos ha)
        (div_le_div_of_nonneg_left (norm_nonneg _) hBpos hb)
    _ ≤ _ := by linarith [le_max_left (‖w-a‖/A) (‖w-b‖/B), le_max_right (‖w-a‖/A) (‖w-b‖/B)]

/-- Bound a normalized separation by the smaller of the two original
distances in logarithmic scale. The exact-root cases are excluded here. -/
theorem normalized_root_separation_rpow (X : ℝ) (hX : 1 < X) (w a b : ℂ)
    (ha : 0 < cappedRootDistance w a) (hb : 0 < cappedRootDistance w b) :
    normalizedRootSeparation a b ≤ 2 * X^(-min
      (-Real.log (cappedRootDistance w a) / Real.log X)
      (-Real.log (cappedRootDistance w b) / Real.log X)) := by
  have hX0 := zero_lt_one.trans hX
  have hl := Real.log_pos hX
  have hscale (u : ℝ) (hu : 0 < u) : X^(-(-Real.log u / Real.log X)) = u := by
    rw [Real.rpow_def_of_pos hX0, show Real.log X * (-(-Real.log u / Real.log X)) = Real.log u by
      field_simp [hl.ne'] <;> ring, Real.exp_log hu]
  apply (normalized_root_separation_le w a b).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply max_le
  · exact (hscale _ ha).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le hX.le (neg_le_neg (min_le_left _ _)))
  · exact (hscale _ hb).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le hX.le (neg_le_neg (min_le_right _ _)))

private def scaledFactorHom (R : ℝ) : Polynomial ℤ →+* Polynomial ℂ :=
  (Polynomial.compRingHom (C (R : ℂ) * X)).comp (Polynomial.mapRingHom (Int.castRingHom ℂ))

private def mahlerMeasureHom : Polynomial ℂ →* ℝ where
  toFun := Polynomial.mahlerMeasure
  map_one' := mahlerMeasure_one
  map_mul' := mahlerMeasure_mul

private def scaledMeasure (R : ℝ) : Polynomial ℤ →* ℝ :=
  mahlerMeasureHom.comp (scaledFactorHom R).toMonoidHom

def scaledMahlerHeight (R : ℝ) (g : Polynomial ℤ) : ℝ :=
  (scaledFactor g R).mahlerMeasure / R^g.natDegree

/-- The multiplicity-weighted heights are an exact factorization of the
scaled Mahler measure, including the content and the trailing power of X. -/
theorem scaled_factorization_measure {ι : Type*} (indices : Finset ι) (g : ι → Polynomial ℤ)
    (multiplicity : ι → ℕ) (f : Polynomial ℤ) (c : ℤ) (a : ℕ) (R : ℝ) (hR : 0 < R)
    (hf : f = C c * X^a * ∏ i ∈ indices, (g i)^(multiplicity i)) :
    (scaledFactor f R).mahlerMeasure =
      |(c : ℝ)| * R^(a + ∑ i ∈ indices, multiplicity i * (g i).natDegree) *
        ∏ i ∈ indices, (scaledMahlerHeight R (g i))^(multiplicity i) := by
  have hc : scaledMeasure R (C c) = |(c : ℝ)| := by
    change (scaledFactor (C c) R).mahlerMeasure = _
    rw [scaledFactor, Polynomial.map_C, C_comp, mahlerMeasure_const]
    change ‖(c : ℂ)‖ = |(c : ℝ)|
    simp
  have hX : scaledMeasure R (X : Polynomial ℤ) = R := by
    have hXM : (X : Polynomial ℂ).mahlerMeasure = 1 := by simpa using mahlerMeasure_X_sub_C 0
    change (scaledFactor X R).mahlerMeasure = _
    rw [scaledFactor, Polynomial.map_X, X_comp, mahlerMeasure_mul,
      mahlerMeasure_const, hXM, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hfac (i : ι) : scaledMeasure R (g i) ^ multiplicity i =
      R^(multiplicity i * (g i).natDegree) * scaledMahlerHeight R (g i)^multiplicity i := by
    change (scaledFactor (g i) R).mahlerMeasure ^ multiplicity i = _
    have h := pow_ne_zero (g i).natDegree hR.ne'
    rw [Nat.mul_comm (multiplicity i), pow_mul, scaledMahlerHeight, div_pow]
    field_simp [pow_ne_zero (multiplicity i) h]
  change scaledMeasure R f = _
  rw [hf, map_mul, map_mul, map_pow, hc, hX, map_prod]
  simp only [map_pow, hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add]
  ring

end
end E365M1
