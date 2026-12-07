import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Normalized root distances and coefficient heights for M1.07.
The multiset of roots includes all multiplicities. -/

namespace E365M1
open Polynomial
noncomputable section

def cappedRootDistance (w z : ℂ) : ℝ := min 1 (‖w-z‖ / max 1 ‖z‖)

theorem cappedRootDistance_nonneg (w z : ℂ) : 0 ≤ cappedRootDistance w z :=
  le_min zero_le_one (div_nonneg (norm_nonneg _) (by positivity))

theorem normalized_root_product (f : Polynomial ℂ) (w : ℂ) :
    f.mahlerMeasure * (f.roots.map (cappedRootDistance w)).prod ≤ ‖f.eval w‖ := by
  have heval := congrArg norm ((IsAlgClosed.splits f).eval_eq_prod_roots w)
  rw [norm_mul] at heval
  have hprod : ‖(f.roots.map (fun a => w-a)).prod‖ =
      (f.roots.map (fun a => ‖w-a‖)).prod := by
    induction f.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  rw [hprod] at heval
  rw [heval, f.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← Multiset.prod_map_mul]
  apply Multiset.prod_map_le_prod_map₀
  · intro z _
    exact mul_nonneg (by positivity) (cappedRootDistance_nonneg w z)
  · intro z _
    have hmax : 0 < max (1:ℝ) ‖z‖ := zero_lt_one.trans_le (le_max_left _ _)
    calc
      _ ≤ max 1 ‖z‖ * (‖w-z‖ / max 1 ‖z‖) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hmax.le
      _ = _ := by field_simp

/-- The logarithmic mass lower bound at an actual non-root. Multiplicities
are counted by the polynomial's canonical complex root multiset. -/
theorem root_mass_lower (f : Polynomial ℂ) (w : ℂ) (X C : ℝ)
    (hX : 1 < X) (hC : 0 < C) (hne : f.eval w ≠ 0)
    (hvalue : ‖f.eval w‖ ≤ C * f.mahlerMeasure / X) :
    1 - Real.log C / Real.log X ≤
      (f.roots.map (fun z => - Real.log (cappedRootDistance w z) / Real.log X)).sum := by
  have hf : f ≠ 0 := fun h => hne (by simp [h])
  have hM := f.mahlerMeasure_pos_of_ne_zero hf
  have hX0 : 0 < X := zero_lt_one.trans hX
  have hlogX : 0 < Real.log X := Real.log_pos hX
  have hdist : ∀ z ∈ f.roots, 0 < cappedRootDistance w z := by
    intro z hz
    apply lt_min zero_lt_one (div_pos _ (by positivity))
    apply norm_pos_iff.mpr
    intro hz'
    exact hne (by rw [sub_eq_zero.mp hz']; exact (Polynomial.mem_roots hf).mp hz |>.eq_zero)
  have hprod : 0 < (f.roots.map (cappedRootDistance w)).prod := by
    apply Multiset.prod_pos
    intro t ht
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ht
    exact hdist z hz
  have hprodBound : (f.roots.map (cappedRootDistance w)).prod ≤ C / X := by
    apply le_of_mul_le_mul_left _ hM
    calc
      _ ≤ ‖f.eval w‖ := normalized_root_product f w
      _ ≤ C * f.mahlerMeasure / X := hvalue
      _ = _ := by ring
  have hlog := Real.log_le_log hprod hprodBound
  rw [Real.log_div hC.ne' hX0.ne', Real.log_multiset_prod
    (fun t ht => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ht
      exact (hdist z hz).ne')] at hlog
  rw [Multiset.map_map, Function.comp_def] at hlog
  have hsum : (f.roots.map (fun z => - Real.log (cappedRootDistance w z) / Real.log X)).sum =
      -(f.roots.map (fun z => Real.log (cappedRootDistance w z))).sum / Real.log X := by
    induction f.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]; ring
  rw [hsum, le_div_iff₀ hlogX]
  calc
    _ = Real.log X - Real.log C := by field_simp
    _ ≤ _ := by linarith

/-- Actual rescaling of an integral factor, retaining the same coefficient
indices in the unscaled polynomial. -/
def scaledFactor (g : Polynomial ℤ) (R : ℝ) : Polynomial ℂ :=
  (g.map (Int.castRingHom ℂ)).comp (C (R:ℂ) * X)

theorem scaledFactor_degree (g : Polynomial ℤ) (R : ℝ) (hR : 0 < R) :
    (scaledFactor g R).natDegree = g.natDegree := by
  have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [scaledFactor, Polynomial.natDegree_comp, natDegree_C_mul_X _ hr, mul_one]
  exact natDegree_map_eq_of_injective Int.cast_injective g

/-- Nonnegative scaled logarithmic factor height follows from the original
nonzero integer leading coefficient. -/
theorem scaled_factor_height_ge_one (g : Polynomial ℤ) (hg : g ≠ 0) (R : ℝ) (hR : 0 < R) :
    1 ≤ (scaledFactor g R).mahlerMeasure / R^g.natDegree := by
  have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hlead : 1 ≤ ‖(g.leadingCoeff : ℂ)‖ := by
    have hi : (1 : ℤ) ≤ |g.leadingCoeff| := Int.one_le_abs (leadingCoeff_ne_zero.mpr hg)
    have h : (1:ℝ) ≤ |(g.leadingCoeff : ℝ)| := by exact_mod_cast hi
    simpa using h
  apply (le_div_iff₀ (pow_pos hR _)).mpr
  have h := (scaledFactor g R).leadingCoeff_le_mahlerMeasure
  have hl : (scaledFactor g R).leadingCoeff = (g.leadingCoeff : ℂ) * (R : ℂ)^g.natDegree := by
    rw [scaledFactor, leadingCoeff_comp (by rw [natDegree_C_mul_X _ hr]; omega),
      leadingCoeff_C_mul_X, leadingCoeff_map_of_injective Int.cast_injective,
      natDegree_map_eq_of_injective Int.cast_injective]
    rfl
  rw [hl, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at h
  exact (mul_le_mul_of_nonneg_right hlead (by positivity)).trans h

/-- Coefficient envelope used to enumerate a bin of integral factors. -/
theorem scaled_factor_coefficient_le (g : Polynomial ℤ) (R : ℝ) (hR : 1 ≤ R)
    (i : ℕ) (hi : i ≤ g.natDegree) :
    |(g.coeff i : ℝ)| ≤ (g.natDegree.choose i : ℝ) *
      ((scaledFactor g R).mahlerMeasure / R^g.natDegree) * R^(g.natDegree-i) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hmc := (scaledFactor g R).norm_coeff_le_choose_mul_mahlerMeasure i
  rw [scaledFactor_degree g R hR0] at hmc
  have hcoeff : (scaledFactor g R).coeff i = (g.coeff i : ℂ) * (R:ℂ)^i := by
    simp [scaledFactor]
  rw [hcoeff, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0] at hmc
  have hc : ‖(g.coeff i : ℂ)‖ = |(g.coeff i : ℝ)| := by simp
  rw [hc] at hmc
  have hmc := (le_div_iff₀ (pow_pos hR0 i)).2 hmc
  calc
    _ ≤ (g.natDegree.choose i : ℝ) * (scaledFactor g R).mahlerMeasure / R^i := hmc
    _ = _ := by
      have hpow : R^g.natDegree = R^i * R^(g.natDegree-i) := by
        rw [← pow_add, Nat.add_sub_of_le hi]
      rw [hpow]
      field_simp

end
end E365M1
