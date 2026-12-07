import E365M1.CompactTiltParameters
import Mathlib.Logic.Equiv.Fin.Basic
import E365M1.TiltedJetData
import E365M1.TiltedSeed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-! The integral jet certificates at seed one detect the actual translated
cusp sections at every nonzero seed. The chosen tilt is still an integer. -/
namespace E365M1
open Polynomial P0365Subquarter
open scoped BigOperators
noncomputable section

def cuspSeedTerm (v y : ℂ) (i j : ℕ) : Polynomial (Polynomial ℂ) :=
  C (C v * (X + C y)^(2*i)) * (X + C ((X + C y)^3))^j

def cuspSeedPolynomial {n : ℕ} (q : ℕ) (v : Fin n → ℂ) (y : ℂ) :
    Polynomial (Polynomial ℂ) :=
  ∑ k, cuspSeedTerm (v k) y (k.val/(q+1)) (k.val%(q+1))

/-- The nested polynomial evaluates to the translated source equation
in the coordinates w=y+x and t=w³+z. -/
theorem cusp_seed_evaluation {n : ℕ} (q : ℕ) (v : Fin n → ℂ) (y x z : ℂ) :
    ((cuspSeedPolynomial q v y).eval (C z)).eval x =
      ∑ k, v k * ((y+x)^2)^(k.val/(q+1)) * ((y+x)^3+z)^(k.val%(q+1)) := by
  simp only [cuspSeedPolynomial, eval_finsetSum, cuspSeedTerm, eval_mul, eval_C,
    eval_add, eval_X, eval_pow, ← pow_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [add_comm x y, add_comm z]

private theorem scaled_term_jet (v y : ℂ) (i j a b : ℕ) :
    y^(a+3*b) * (((cuspSeedTerm v y i j).coeff b).coeff a) =
      (jetEntry i j a b : ℂ) * (v * y^(2*i+3*j)) := by
  let w : Polynomial ℂ := X + C y
  have hp : (cuspSeedTerm v y i j).coeff b =
      C (v * (j.choose b : ℂ)) * w^(2*i+3*(j-b)) := by
    rw [cuspSeedTerm, coeff_C_mul, coeff_X_add_C_pow, C_mul, pow_add]
    change C v * w^(2*i) * ((w^3)^(j-b) * (j.choose b : Polynomial ℂ)) = _
    simp only [map_natCast, pow_mul]
    ring
  rw [hp, coeff_C_mul]
  change y^(a+3*b) * (v * _ * (((X+C y)^(2*i+3*(j-b))).coeff a)) = _
  rw [coeff_X_add_C_pow]
  simp only [jetEntry, Int.cast_mul, Int.cast_natCast]
  by_cases hb : b ≤ j
  · by_cases ha : a ≤ 2*i+3*(j-b)
    · have he : (a+3*b)+(2*i+3*(j-b)-a) = 2*i+3*j := by omega
      rw [← he, pow_add y (a+3*b)]
      ring
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ha)]
      simp
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hb)]
    simp

/-- After multiplication by y^(a+3b), a jet at y is a row of the
certified integer matrix applied to the rescaled source coefficients. -/
theorem transport_cusp_jet {n : ℕ} (q : ℕ) (v : Fin n → ℂ) (y : ℂ) (a b : ℕ) :
    y^(a+3*b) * (((cuspSeedPolynomial q v y).coeff b).coeff a) =
      ∑ k, (jetEntry (k.val/(q+1)) (k.val%(q+1)) a b : ℂ) *
        (v k * y^(2*(k.val/(q+1))+3*(k.val%(q+1)))) := by
  simp only [cuspSeedPolynomial, finsetSum_coeff, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => scaled_term_jet _ _ _ _ _ _)

inductive CertifiedJetShape : ℕ → ℕ → ℕ → Prop where
  | shape22 : CertifiedJetShape 9 2 7
  | shape23 : CertifiedJetShape 12 3 8
  | shape32 : CertifiedJetShape 12 2 8
  | shape33 : CertifiedJetShape 16 3 10
  | shape42 : CertifiedJetShape 15 2 10
  | shape43 : CertifiedJetShape 20 3 12
  | shape52 : CertifiedJetShape 18 2 11
  | shape53 : CertifiedJetShape 24 3 13

/-- Every nonzero coefficient vector in any of the eight checked shapes
has one of the specified integer tilts at each positive or nonzero complex
seed, with trailing degree bounded by that shape's exact cutoff. -/
def CuspSeedMultiplicityBound : Prop :=
  ∀ {n q cutoff : ℕ} (hs : CertifiedJetShape n q cutoff)
    (v : Fin n → ℂ) (hv : v ≠ 0) (y : ℂ) (hy : y ≠ 0),
    ∃ j : Fin (q+1), let P := (cuspSeedPolynomial q v y).eval (C (-(j.val : ℂ))*X^6)
      P ≠ 0 ∧ P.natTrailingDegree ≤ cutoff

theorem tilt_at_nondegenerate_seed : CuspSeedMultiplicityBound := by
  intro n q cutoff hs v hv y hy
  let P := cuspSeedPolynomial q v y
  have hdeg : P.natDegree ≤ q := by
    apply natDegree_sum_le_of_forall_le
    intro k _
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_pow_le.trans
    rw [natDegree_X_add_C, Nat.mul_one]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  apply exists_tilt_of_bounded_weight P q cutoff hdeg
  by_contra! hall
  let u := fun k : Fin n => v k * y^(2*(k.val/(q+1))+3*(k.val%(q+1)))
  have hu (a b : ℕ) (hw : a+6*b ≤ cutoff) :
      ∑ k : Fin n, (jetEntry (k.val/(q+1)) (k.val%(q+1)) a b : ℂ) * u k = 0 := by
    rw [show (∑ k : Fin n, (jetEntry (k.val/(q+1)) (k.val%(q+1)) a b : ℂ) * u k) =
      y^(a+3*b) * ((P.coeff b).coeff a) from (transport_cusp_jet q v y a b).symm]
    by_cases hb : b ≤ q
    · rw [hall a b hb hw, mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (Nat.lt_of_not_ge hb)), coeff_zero, mul_zero]
  have hzero : u = 0 := by
    cases hs
    case shape22 => exact tilted_jet_cutoff_22 u hu
    case shape23 => exact tilted_jet_cutoff_23 u hu
    case shape32 => exact tilted_jet_cutoff_32 u hu
    case shape33 => exact tilted_jet_cutoff_33 u hu
    case shape42 => exact tilted_jet_cutoff_42 u hu
    case shape43 => exact tilted_jet_cutoff_43 u hu
    case shape52 => exact tilted_jet_cutoff_52 u hu
    case shape53 => exact tilted_jet_cutoff_53 u hu
  apply hv
  funext k
  exact (mul_eq_zero.mp (congrFun hzero k)).resolve_right (pow_ne_zero _ hy)

/-- Apply the eight shape certificates to the actual normalized coefficients
and the original positive seed. -/
def sourceSeedRestriction (r q : ℕ) (F : SourcePolynomial) (R y : ℝ) (j : Fin (q+1)) :
    Polynomial ℂ :=
  (cuspSeedPolynomial q (fun k : Fin ((r+1)*(q+1)) =>
    (sourceTiltParameter r q F R y).1 (finProdFinEquiv.symm k)) y).eval (C (-(j.val : ℂ))*X^6)

theorem normalized_source_has_bounded_tilt (r q cutoff : ℕ)
    (hs : CertifiedJetShape ((r+1)*(q+1)) q cutoff)
    (F : SourcePolynomial) (hF : F ≠ 0) (hrect : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q)
    (R y : ℝ) (hR : 0 < R) (hy : 0 < y) :
    ∃ j : Fin (q+1), sourceSeedRestriction r q F R y j ≠ 0 ∧
      (sourceSeedRestriction r q F R y j).natTrailingDegree ≤ cutoff := by
  let c := (sourceTiltParameter r q F R y).1
  have hsphere := (normalized_source_parameter_mem r q F R y y y hF hrect hR ⟨le_rfl, le_rfl⟩).1
  have hc : c ≠ 0 := by
    intro hz
    change dist c 0 = 1 at hsphere
    simp [hz] at hsphere
  have hv : (fun k : Fin ((r+1)*(q+1)) => c (finProdFinEquiv.symm k)) ≠ 0 := by
    intro hz
    apply hc
    funext a
    simpa only [Equiv.symm_apply_apply, Pi.zero_apply] using congrFun hz (finProdFinEquiv a)
  exact tilt_at_nondegenerate_seed hs _ hv y (by exact_mod_cast hy.ne')

end
end E365M1
