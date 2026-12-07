import E365M1.GoodReductionProduct
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Int.NatAbs

/-! A single polynomial in the coefficient height bounds the whole
bad-prime product of every nonsquare integral polynomial of degree at most four. -/
namespace E365M1
open Polynomial
noncomputable section

private theorem coeff_of_divisor (P J : Polynomial ℤ) (hP : P ≠ 0) (hD : P.natDegree ≤ 4)
    (hd : J ∣ P) (H : ℕ) (hH : ∀ k, (P.coeff k).natAbs ≤ H) (i : ℕ) :
    (J.coeff i).natAbs ≤ 80*H := by
  obtain ⟨K,hfac⟩ := hd
  have hK : K ≠ 0 := by rintro rfl; apply hP; simpa using hfac
  let φ := Int.castRingHom ℂ
  have hi : Function.Injective φ := Int.cast_injective
  have hm : 1 ≤ (K.map φ).mahlerMeasure := by
    apply one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
    rw [Polynomial.leadingCoeff_map_of_injective hi]
    change 1 ≤ ‖(K.leadingCoeff : ℂ)‖
    rw [Complex.norm_intCast,← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hK)
  have hnorm (k : ℕ) : ‖(P.map φ).coeff k‖ ≤ (H:ℝ) := by
    rw [coeff_map]
    change ‖(P.coeff k : ℂ)‖ ≤ _
    rw [Complex.norm_intCast,← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast hH k
  have hcard : (P.map φ).support.card ≤ 5 := by
    have ht := (P.map φ).card_supp_le_succ_natDegree
    rw [natDegree_map_eq_of_injective hi] at ht
    omega
  have hmass : (P.map φ).mahlerMeasure ≤ 5*(H:ℝ) := by
    apply (mahlerMeasure_le_sum_norm_coeff _).trans
    change (∑ k ∈ (P.map φ).support, ‖(P.map φ).coeff k‖) ≤ _
    calc
      _ ≤ ∑ _k ∈ (P.map φ).support, (H : ℝ) := Finset.sum_le_sum (fun k _ => hnorm k)
      _ = ((P.map φ).support.card : ℝ) * H := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hJd := (natDegree_le_of_dvd (Dvd.intro K hfac.symm) hP).trans hD
  have hc : (J.map φ).natDegree.choose i ≤ 16 := by
    rw [natDegree_map_eq_of_injective hi]
    exact (Nat.choose_le_two_pow _ _).trans (by exact Nat.pow_le_pow_right (by decide : 0 < 2) hJd)
  have hb := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i (J.map φ) (K.map φ) hm
  rw [← Polynomial.map_mul,← hfac,coeff_map] at hb
  change ‖(J.coeff i : ℂ)‖ ≤ _ at hb
  rw [Complex.norm_intCast,← Int.cast_abs,← Nat.cast_natAbs] at hb
  have h : ((J.coeff i).natAbs : ℝ) ≤ 16*(5*H) := hb.trans
    (mul_le_mul (by exact_mod_cast hc) hmass (mahlerMeasure_nonneg _) (by norm_num))
  exact_mod_cast (show ((J.coeff i).natAbs : ℝ) ≤ 80*H by linarith)

private theorem det_natAbs_bound (m B : ℕ) (M : Matrix (Fin m) (Fin m) ℤ)
    (h : ∀ i j, (M i j).natAbs ≤ B) : M.det.natAbs ≤ m.factorial*B^m := by
  classical
  rw [Matrix.det_apply']
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), B^m := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Int.natAbs_mul]
      simp only [Int.cast_id,Int.units_natAbs,one_mul]
      change Int.natAbsHom (∏ i, M (σ i) i) ≤ B^m
      rw [map_prod]
      calc
        _ ≤ ∏ _i : Fin m, B := Finset.prod_le_prod' (fun i _ => h (σ i) i)
        _ = _ := by simp
    _ = m.factorial*B^m := by simp [Fintype.card_perm]

private theorem res_height (J : Polynomial ℤ) (hD : J.natDegree ≤ 4) (H : ℕ)
    (hH : ∀ k, (J.coeff k).natAbs ≤ H) :
    (J.resultant J.derivative).natAbs ≤ 5040*(4*H+1)^7 := by
  have hs : J.natDegree + J.derivative.natDegree ≤ 7 := by
    have := natDegree_derivative_le J
    omega
  have hd (k : ℕ) : (J.derivative.coeff k).natAbs ≤ 4*H+1 := by
    rw [coeff_derivative]
    by_cases hk : k + 1 ≤ J.natDegree
    · have hn : (((k : ℤ) + 1).natAbs) = k+1 := by exact_mod_cast Int.natAbs_natCast (k+1)
      rw [Int.natAbs_mul,hn]
      have := Nat.mul_le_mul (hH (k+1)) (hk.trans hD)
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : J.natDegree < k+1),zero_mul]
      simp
  unfold Polynomial.resultant
  apply (det_natAbs_bound _ (4*H+1) _ ?_).trans
  · exact Nat.mul_le_mul (Nat.factorial_le hs) (Nat.pow_le_pow_right (by omega) hs)
  · intro i j
    induction j using Fin.addCases <;> simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right]
    all_goals split_ifs
    all_goals first | exact hd _ | exact (hH _).trans (by omega) | simp

/-- The excluded integer comes from P itself; its height and its good
reduction property hold uniformly for every quartic and every prime. -/
theorem polynomial_height_good_quartic_product (P : Polynomial ℤ) (hD : P.natDegree ≤ 4)
    (hns : ∀ t : ℂ, ∀ S : Polynomial ℂ, P.map (Int.castRingHom ℂ) ≠ C t*S^2)
    (H : ℕ) (hH : ∀ k, (P.coeff k).natAbs ≤ H) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 2*(80*H)^2*(5040*(4*(80*H)+1)^7) ∧
      ∀ (p : ℕ) (hp : p.Prime), (¬p ∣ N) → @goodQuarticReduction P p ⟨hp⟩ := by
  obtain ⟨J,Q,he,hpos,hgood⟩ := nonsquare_quartic_exclusion_factors P hD hns
  have hp : P ≠ 0 := by rintro rfl; exact hns 0 0 (by simp)
  have hdj : J ∣ P := he ▸ dvd_mul_left _ _
  have hdq : Q ∣ P := he ▸ (dvd_pow_self Q (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)
  have hbJ := coeff_of_divisor P J hp hD hdj H hH
  have hbQ := coeff_of_divisor P Q hp hD hdq H hH
  have hr := res_height J ((natDegree_le_of_dvd hdj hp).trans hD) _ hbJ
  refine ⟨_,hpos,?_,hgood⟩
  simp only [quarticExclusionProduct,Int.natAbs_mul]
  change 2*(J.leadingCoeff.natAbs)*(Q.leadingCoeff.natAbs)*_ ≤ _
  rw [pow_two]
  calc
    _ ≤ (2*(80*H)*(80*H))*(5040*(4*(80*H)+1)^7) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hbJ J.natDegree)) (hbQ Q.natDegree)) hr
    _ = _ := by ring

end
end E365M1
