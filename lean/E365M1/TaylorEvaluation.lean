import E365M1.UniformReducedChart
import E365M1.WeightedAlternant
import E365M1.ClearedRectangle

/-! Truncate the reduced analytic sections at a common order and evaluate
their coefficient vectors at the actual tangential coordinates. The Taylor
coefficient for a column is shared by all rows. -/
namespace E365M1
open Polynomial
open scoped BigOperators
noncomputable section

private theorem eval_vector_bound {m : ℕ} (c : Coefficients m) (x : ℂ) (hx : ‖x‖ ≤ 1) :
    ‖(coefficientPolynomial m c).eval x‖ ≤ m * ‖c‖ := by
  rw [coefficientPolynomial_eval]
  calc
    _ ≤ ∑ i : Fin m, ‖c i * x^(i : ℕ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, ‖c‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans
        (norm_le_pi_norm c i)
    _ = _ := by simp

private theorem eval_truncated_vector {m : ℕ} (a : ℕ → Coefficients m) (d : ℕ) (x z : ℂ) :
    (coefficientPolynomial m (∑ n ∈ Finset.range d, z^n • a n)).eval x =
      ∑ k : Fin m × Fin d, a k.2 k.1 * (x^k.1.val*z^k.2.val) := by
  rw [coefficientPolynomial_eval, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- The Cauchy remainder on half the disc saves the requested real power
as soon as the finite truncation order times the normal exponent reaches it. -/
theorem cauchy_tail_at_box_scale (X R B ω W : ℝ) (d : ℕ) (z : ℂ)
    (hx : 1 ≤ X) (hR : 0 < R) (hB : 0 ≤ B)
    (hz : ‖z‖ ≤ X^(-ω)) (hhalf : ‖z‖ / R ≤ 1/2)
    (hd : W ≤ ω * d) :
    B*(‖z‖/R)^d/(1-‖z‖/R) ≤ (2*B/R^d)*X^(-W) := by
  have hx0 := zero_lt_one.trans_le hx
  have hrp : 0 < R^d := pow_pos hR _
  have hz' : ‖z‖^d ≤ X^(-W) := by
    calc
      _ ≤ (X^(-ω))^d := pow_le_pow_left₀ (norm_nonneg _) hz _
      _ = X^((-ω)*(d : ℝ)) := (Real.rpow_mul_natCast hx0.le _ d).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hnum : B*(‖z‖/R)^d ≤ (B/R^d)*X^(-W) := by
    rw [div_pow]
    calc
      _ = (B/R^d)*‖z‖^d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hz' (div_nonneg hB hrp.le)
  apply (div_le_iff₀ (show 0 < 1-‖z‖/R by linarith)).mpr
  apply hnum.trans
  have hnon : 0 ≤ (2*B/R^d)*X^(-W) := by positivity
  calc
    _ = ((2*B/R^d)*X^(-W))*(1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hnon

/-- Analytic input on one reduced chart implies an explicit weighted bound
on the source matrix. The matrix is the scaled rectangle formed from
the specified numerator and denominator entries and the selected columns. -/
def ReducedTaylorSourceMinor : Prop :=
  ∀ (h m d : ℕ) (X μ ω W R A B : ℝ) (scale : ℂ)
    (hx : 1 ≤ X) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hW : 0 ≤ W)
    (hR : 0 < R) (hA : 1 ≤ A) (hB : 0 ≤ B) (hD : W ≤ ω*d)
    (b den u v I J : Fin h → ℕ) (x z : Fin h → ℂ)
    (g : Fin h → Fin h → Coefficients m) (a : Fin h → ℕ → Coefficients m)
    (htan : ∀ i, ‖x i‖ ≤ X^(-μ)) (hnor : ∀ i, ‖z i‖ ≤ X^(-ω))
    (hhalf : ∀ i, ‖z i‖/R ≤ 1/2)
    (hcoef : ∀ j (n : Fin d), ‖a j n‖ ≤ A)
    (heval : ∀ i j, (coefficientPolynomial m (g i j)).eval (x i) =
      scaledRectangleMatrix scale b den u v I J i j)
    (hcauchy : ∀ i j, ‖g i j - ∑ n ∈ Finset.range d, (z i)^n • a j n‖ ≤
      B*(‖z i‖/R)^d/(1-‖z i‖/R))
    (hweights : ∀ f : Fin h → Fin m × Fin d, Function.Injective f →
      W ≤ ∑ j, (μ*(f j).1.val + ω*(f j).2.val)),
    let V := max 1 ((m : ℝ)*(2*B/R^d))
    ‖(scaledRectangleMatrix scale b den u v I J).det‖ ≤
      ((Fintype.card ((Fin m × Fin d) ⊕ Fin h) : ℝ)^h *
        h.factorial * (A*V)^h) * X^(-W)

theorem reduced_taylor_source_minor : ReducedTaylorSourceMinor := by
  intro h m d X μ ω W R A B scale hx hμ hω hW hR hA hB hD b den u v I J x z g a htan hnor hhalf hcoef heval hcauchy hweights
  classical
  intro V
  let modes (k : Fin m × Fin d) (i : Fin h) := x i ^ k.1.val * z i ^ k.2.val
  let w (k : Fin m × Fin d) : ℝ := μ*k.1.val + ω*k.2.val
  let coeff (j : Fin h) (k : Fin m × Fin d) := a j k.2 k.1
  let pol (i j : Fin h) := ∑ n ∈ Finset.range d, z i ^ n • a j n
  let rem (i j : Fin h) := (coefficientPolynomial m (g i j - pol i j)).eval (x i)
  have hX : 0 < X := zero_lt_one.trans_le hx
  have hV : 1 ≤ V := le_max_left _ _
  have hxi (i : Fin h) : ‖x i‖ ≤ 1 := by
    exact (htan i).trans (by simpa using
      (Real.rpow_le_rpow_of_exponent_le hx (show -μ ≤ 0 by linarith)))
  have hm (k : Fin m × Fin d) (i : Fin h) : ‖modes k i‖ ≤ V*X^(-w k) := by
    change ‖x i ^ k.1.val * z i ^ k.2.val‖ ≤ _
    rw [norm_mul, norm_pow, norm_pow]
    calc
      _ ≤ (X^(-μ))^k.1.val * (X^(-ω))^k.2.val :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (htan i) _)
          (pow_le_pow_left₀ (norm_nonneg _) (hnor i) _) (by positivity) (by positivity)
      _ = X^(-w k) := by
        rw [← Real.rpow_mul_natCast hX.le, ← Real.rpow_mul_natCast hX.le, ← Real.rpow_add hX]
        congr 1
        dsimp [w]; ring
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hX.le _) hV
  have hrem (i j : Fin h) : ‖rem i j‖ ≤ V*X^(-W) := by
    apply (eval_vector_bound _ _ (hxi i)).trans
    have h := (hcauchy i j).trans (cauchy_tail_at_box_scale X R B ω W d (z i)
      hx hR hB (hnor i) (hhalf i) hD)
    calc
      _ ≤ (m : ℝ)*((2*B/R^d)*X^(-W)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (m*(2*B/R^d))*X^(-W) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hX.le _)
  have he (i j : Fin h) : (∑ k, coeff j k * modes k i) + rem i j =
      scaledRectangleMatrix scale b den u v I J i j := by
    change (∑ k : Fin m × Fin d, a j k.2 k.1 * (x i^k.1.val*z i^k.2.val)) +
      (coefficientPolynomial m (g i j-pol i j)).eval (x i) = _
    rw [← eval_truncated_vector, map_sub, eval_sub, ← heval]
    change (coefficientPolynomial m (pol i j)).eval (x i) + (_ - _) = _
    abel
  have hd := weighted_taylor_determinant_with_remainder X A V W hx hA (zero_le_one.trans hV)
    hW w modes coeff rem (fun k => by dsimp [w]; positivity) hm
    (fun j k => (norm_le_pi_norm (a j k.2) k.1).trans (hcoef j k.2)) hrem hweights
  have hmat : Matrix.of (fun i j => (∑ k, coeff j k * modes k i) + rem i j) =
      scaledRectangleMatrix scale b den u v I J := by
    ext i j
    exact he i j
  rw [hmat] at hd
  simpa only [Fintype.card_fin] using hd

end
end E365M1
