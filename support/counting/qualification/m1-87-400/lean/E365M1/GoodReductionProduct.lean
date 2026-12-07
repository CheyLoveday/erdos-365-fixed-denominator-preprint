import E365M1.SieveReduction
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! An integer resultant excludes every prime where the odd part of the
original quartic could become constant or inseparable. -/
namespace E365M1
open Polynomial
open scoped nonZeroDivisors
noncomputable section

private theorem squarefree_over_rationals (J : Polynomial ℤ) (hJ : Squarefree J) (h0 : J ≠ 0) :
    Squarefree (J.map (algebraMap ℤ ℚ)) := by
  intro f hf
  let φ := algebraMap ℤ ℚ
  have hJ' : J.map φ ≠ 0 := fun h => h0 ((Polynomial.map_injective φ (IsFractionRing.injective _ _)).eq_iff.mp (h.trans (Polynomial.map_zero φ).symm))
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp only [zero_mul,zero_dvd_iff] at hf
    exact hJ' hf
  let T := IsLocalization.integerNormalization (nonZeroDivisors ℤ) f
  obtain ⟨b,hb,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hT : T ≠ 0 := fun h => hf0 (IsFractionRing.integerNormalization_eq_zero_iff.mp h)
  have hK : T.map φ = C (b : ℚ) * f := by
    change T.map φ = (algebraMap ℤ (Polynomial ℚ) b) * f
    simpa only [Algebra.smul_def] using he
  have hc : (T.content : ℚ) ≠ 0 := by exact_mod_cast mt Polynomial.content_eq_zero_iff.mp hT
  have ha : Associated (T.primPart.map φ) f := by
    have h1 : Associated (T.map φ) f := hK ▸ associated_unit_mul_left _ _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by exact_mod_cast hb0)))
    have he' := congrArg (fun u : Polynomial ℤ => u.map φ) T.eq_C_content_mul_primPart
    change T.map φ = (C T.content*T.primPart).map φ at he'
    rw [Polynomial.map_mul,Polynomial.map_C] at he'
    have h2 : Associated (T.map φ) (T.primPart.map φ) := he' ▸ associated_unit_mul_left _ _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
    exact h2.symm.trans h1
  have hd : T.primPart*T.primPart ∣ J := by
    apply (T.isPrimitive_primPart.mul T.isPrimitive_primPart).dvd_of_fraction_map_dvd_fraction_map (K := ℚ)
    rw [Polynomial.map_mul]
    exact (ha.mul_mul ha).dvd.trans hf
  exact ha.isUnit ((hJ _ hd).map (Polynomial.mapRingHom φ))

def quarticExclusionProduct (J Q : Polynomial ℤ) : ℕ :=
  (2*J.leadingCoeff*Q.leadingCoeff*J.resultant J.derivative).natAbs

theorem quartic_exclusion_reduction (P J Q : Polynomial ℤ) (hfac : P=Q^2*J)
    (hJ : 0 < J.natDegree) (hD : J.natDegree ≤ 4) (hQ : Q.natDegree ≤ 4)
    (p : ℕ) (hp : p.Prime) (h : ¬p ∣ quarticExclusionProduct J Q) :
    @goodQuarticReduction P p ⟨hp⟩ := by
  letI : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  have hprod : φ (2*J.leadingCoeff*Q.leadingCoeff*J.resultant J.derivative) ≠ 0 := by
    intro hz
    exact h (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz))
  simp only [map_mul, mul_ne_zero_iff] at hprod
  have hjlc := hprod.1.1.2
  have hqlc := hprod.1.2
  have hres := hprod.2
  have hjd := natDegree_map_of_leadingCoeff_ne_zero φ hjlc
  have hq0 : Q.map φ ≠ 0 := by
    intro hz
    apply hqlc
    rw [← leadingCoeff_map_of_leadingCoeff_ne_zero φ hqlc,hz,leadingCoeff_zero]
  have hsep : (J.map φ).Separable := by
    obtain ⟨U,V,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant J J.derivative le_rfl le_rfl (Or.inl hJ.ne')
    have hm := congrArg (fun u : Polynomial ℤ => u.map φ) he
    change (J*U+J.derivative*V).map φ = (C (J.resultant J.derivative)).map φ at hm
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,← Polynomial.derivative_map] at hm
    apply (Polynomial.separable_def' _).mpr
    refine ⟨C (φ (J.resultant J.derivative))⁻¹ * U.map φ,C (φ (J.resultant J.derivative))⁻¹ * V.map φ,?_⟩
    calc
      _ = C (φ (J.resultant J.derivative))⁻¹ * ((J.map φ)*(U.map φ)+(J.map φ).derivative*(V.map φ)) := by ring
      _ = 1 := by rw [hm,← C_mul,inv_mul_cancel₀ hres,C_1]
  refine ⟨1,J.map φ,Q.map φ,one_ne_zero,hq0,natDegree_map_le.trans hQ,hsep.squarefree,by simpa only [hjd] using hJ,by simpa only [hjd] using hD,?_⟩
  simp only [hfac,Polynomial.map_mul,Polynomial.map_pow,C_1,one_mul]
  exact mul_comm _ _

/-- Every nonsquare-up-to-scalar integer quartic supplies its own
nonzero exclusion product. All its prime exceptions are explicit. -/
theorem nonsquare_quartic_exclusion_factors (P : Polynomial ℤ) (hD : P.natDegree ≤ 4)
    (hns : ∀ t : ℂ, ∀ S : Polynomial ℂ, P.map (Int.castRingHom ℂ) ≠ C t*S^2) :
    ∃ J Q : Polynomial ℤ, P=Q^2*J ∧
      0 < quarticExclusionProduct J Q ∧
      ∀ (p : ℕ) (hp : p.Prime), (¬p ∣ quarticExclusionProduct J Q) → @goodQuarticReduction P p ⟨hp⟩ := by
  have hp : P ≠ 0 := by
    rintro rfl
    exact hns 0 0 (by simp)
  obtain ⟨Q,J,he,hs⟩ := exists_sq_mul_squarefree P
  have hq : Q ≠ 0 := by rintro rfl; apply hp; simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul] using he.symm
  have hj : J ≠ 0 := by rintro rfl; apply hp; simpa only [mul_zero] using he.symm
  have hdj : 0 < J.natDegree := by
    by_contra! hz
    have hc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz)
    apply hns (J.coeff 0 : ℂ) (Q.map (Int.castRingHom ℂ))
    rw [←he,Polynomial.map_mul,Polynomial.map_pow]
    conv_lhs => arg 2; rw [hc,Polynomial.map_C]
    exact mul_comm _ _
  have hh := (Polynomial.separable_def _).mp (PerfectField.separable_iff_squarefree.mpr (squarefree_over_rationals J hs hj))
  let φ := algebraMap ℤ ℚ
  have hr : J.resultant J.derivative ≠ 0 := by
    have hi : Function.Injective φ := IsFractionRing.injective _ _
    have he' := resultant_ne_zero _ _ hh
    intro hz
    apply he'
    change (J.map φ).resultant ((J.map φ).derivative) = 0
    rw [Polynomial.derivative_map]
    simp only [natDegree_map_eq_of_injective hi,resultant_map_map,hz,map_zero]
  have hpD : Q.natDegree*2 + J.natDegree ≤ 4 := by
    rw [← he, natDegree_mul (pow_ne_zero _ hq) hj, natDegree_pow] at hD
    simpa only [Nat.mul_comm] using hD
  refine ⟨J,Q,he.symm,Int.natAbs_pos.mpr ?_,fun p hp' hn => quartic_exclusion_reduction P J Q he.symm hdj (by omega) (by omega) p hp' hn⟩
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (leadingCoeff_ne_zero.mpr hj)) (leadingCoeff_ne_zero.mpr hq)) hr

end
end E365M1
