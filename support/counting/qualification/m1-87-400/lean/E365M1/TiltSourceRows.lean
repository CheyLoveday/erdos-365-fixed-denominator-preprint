import E365M1.TiltPolynomialChart
import E365M1.ClearedRectangle
import E365M1.SourceWidth
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! Original rational source zeros and individual scaled rectangle entries
in the actual tilted polynomial family of the local Taylor chart. -/
namespace E365M1
open Polynomial P0365Subquarter
open scoped BigOperators
noncomputable section

private theorem exp_inj {r q : ℕ} : Function.Injective (@shapeExponent r q) := by
  intro a b h
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
  exact Prod.ext (Fin.ext (by simpa [shapeExponent] using h0))
    (Fin.ext (by simpa [shapeExponent] using h1))

private theorem reconstruct_shape (r q : ℕ) (F : SourcePolynomial)
    (hr : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q) :
    (∑ t : ShapeIndex r q, MvPolynomial.monomial (shapeExponent t) (F.coeff (shapeExponent t))) = F := by
  classical
  ext e
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases he : e ∈ F.support
  · obtain ⟨hi,hj⟩ := hr e he
    let t : ShapeIndex r q := (⟨e 0,Nat.lt_succ_of_le hi⟩,⟨e 1,Nat.lt_succ_of_le hj⟩)
    have ha : shapeExponent t = e := by ext k; fin_cases k <;> simp [t,shapeExponent]
    rw [← ha]
    simp [exp_inj.eq_iff]
  · have h0 : F.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
    rw [h0]
    apply Finset.sum_eq_zero
    intro t _
    split_ifs with ht
    · simpa [ht] using h0
    · rfl

private theorem rect_value (r q : ℕ) (F : SourcePolynomial)
    (hr : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q) (S T : ℂ) :
    polynomialValue F ![S,T] = ∑ t : ShapeIndex r q, (F.coeff (shapeExponent t) : ℂ) *
      S^t.1.val * T^t.2.val := by
  calc
    _ = polynomialValue (∑ t : ShapeIndex r q,
      MvPolynomial.monomial (shapeExponent t) (F.coeff (shapeExponent t))) ![S,T] := by
        rw [reconstruct_shape r q F hr]
    _ = _ := by
      simp only [polynomialValue, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finsupp.prod_fintype _ _ (by simp)]
      simp [Fin.prod_univ_two, shapeExponent, mul_assoc]

def sourceTangential (R y : ℝ) (b d : ℕ) : ℝ := Real.sqrt (((b : ℝ)/d)/R^2) - y

def sourceTiltNormal (j : ℕ) (R y : ℝ) (b d u v : ℕ) : ℝ :=
  ((v : ℝ)/u)/R^3 - (Real.sqrt (((b : ℝ)/d)/R^2))^3 + j*(sourceTangential R y b d)^6

/-- The chosen tilt returns exactly the monomial used in the scaled
source determinant, including both denominator and tilt signs. -/
theorem actual_tilted_section_value (r q k i j b d u v : ℕ) (F : SourcePolynomial) (R y : ℝ) :
    (tiltedSourceSection k i j (sourceTiltParameter r q F R y)
      (sourceTiltNormal k R y b d u v)).eval ((sourceTangential R y b d : ℝ) : ℂ) =
        ((b : ℂ)/d/(R : ℂ)^2)^i * ((v : ℂ)/u/(R : ℂ)^3)^j := by
  let w := Real.sqrt (((b : ℝ)/d)/R^2)
  have hw : (w : ℂ)^2 = (b : ℂ)/d/(R : ℂ)^2 := by
    have hr : w^2 = (b : ℝ)/d/R^2 := Real.sq_sqrt (by positivity)
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_natCast] using
      congrArg (fun z : ℝ => (z : ℂ)) hr
  change (tiltedSourceSection k i j (sourceTiltParameter r q F R y) _).eval _ = _
  simp only [tiltedSourceSection, sourceTiltParameter, sourceTangential, sourceTiltNormal,
    eval_mul, eval_add, eval_pow, eval_X, eval_C, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_natCast]
  change (((w : ℂ)-y+y)^(2*i) *
    (((w : ℂ)-y+y)^3+(((v : ℂ)/u/(R : ℂ)^3-(w : ℂ)^3+(k : ℂ)*((w : ℂ)-y)^6) +
      (-(k : ℂ))*((w : ℂ)-y)^6))^j) = _
  rw [sub_add_cancel, pow_mul, hw]
  congr 2
  ring

/-- Every rational zero selected by the original grid is an actual zero
of this tilt family. No new row or replacement occurrence is introduced. -/
theorem original_rational_zero_on_tilt (r q k b d u v : ℕ) (F : SourcePolynomial)
    (hr : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q) (R y : ℝ) (hR : 0 < R)
    (hF : polynomialValue F (sourcePoint b d u v) = 0) :
    (tiltedSourceFamily k (sourceTiltParameter r q F R y) (sourceTiltNormal k R y b d u v)).eval
      ((sourceTangential R y b d : ℝ) : ℂ) = 0 := by
  classical
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hcomplex : polynomialValue F ![(b : ℂ)/d,(v : ℂ)/u] = 0 := by
    have hmap (φ : ℚ →+* ℂ) : φ (polynomialValue F (sourcePoint b d u v)) =
        polynomialValue F (φ ∘ sourcePoint b d u v) := by
      unfold polynomialValue
      rw [MvPolynomial.eval₂_comp_left]
      congr 1
      ext c
      simp
    have he := hmap (Rat.castHom ℂ)
    rw [hF, map_zero] at he
    have hv : Rat.castHom ℂ ∘ sourcePoint b d u v = ![(b : ℂ)/d,(v : ℂ)/u] := by
      ext l
      fin_cases l <;> simp [sourcePoint, Function.comp_def]
    rw [hv] at he
    exact he.symm
  rw [rect_value r q F hr] at hcomplex
  let c := ((‖scaledShapeCoefficients r q F R‖⁻¹ : ℝ) : ℂ)
  simp only [tiltedSourceFamily, eval_finsetSum, eval_mul, eval_C, actual_tilted_section_value]
  rw [← (finProdFinEquiv : ShapeIndex r q ≃ Fin ((r+1)*(q+1))).sum_comp]
  calc
    _ = c * (∑ t : ShapeIndex r q, (F.coeff (shapeExponent t) : ℂ) *
      ((b : ℂ)/d)^t.1.val * ((v : ℂ)/u)^t.2.val) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      have hi : (finProdFinEquiv t).val / (q+1) = t.1.val :=
        congrArg (fun s : ShapeIndex r q => s.1.val) (finProdFinEquiv.symm_apply_apply t)
      have hj : (finProdFinEquiv t).val % (q+1) = t.2.val :=
        congrArg (fun s : ShapeIndex r q => s.2.val) (finProdFinEquiv.symm_apply_apply t)
      rw [hi,hj, Equiv.symm_apply_apply]
      change (c * ((F.coeff (shapeExponent t) : ℂ)*(R : ℂ)^(2*t.1.val+3*t.2.val))) *
        (((b : ℂ)/d/(R : ℂ)^2)^t.1.val * ((v : ℂ)/u/(R : ℂ)^3)^t.2.val) = _
      have cancel (a x : ℂ) (ha : a ≠ 0) (n : ℕ) : a^n*(x/a)^n = x^n := by
        rw [← mul_pow]
        congr 1
        field_simp [ha]
      rw [pow_add, pow_mul, pow_mul]
      calc
        _ = c * (F.coeff (shapeExponent t) : ℂ) *
          (((R : ℂ)^2)^t.1.val*(((b : ℂ)/d)/(R : ℂ)^2)^t.1.val) *
          (((R : ℂ)^3)^t.2.val*(((v : ℂ)/u)/(R : ℂ)^3)^t.2.val) := by ring
        _ = _ := by
          rw [cancel _ _ (pow_ne_zero 2 hR'), cancel _ _ (pow_ne_zero 3 hR')]
          ring
    _ = 0 := by rw [hcomplex, mul_zero]

/-- The normal coordinate retains both the measured source width and
the sixth-power tangential displacement at its original seed. -/
theorem actual_tilted_normal_width (j n b d u v : ℕ) (η : ℤ) (hs : OrientedSource n b d u v η)
    {X B E R y t : ℝ} (hX : 0 < X) (hn : X ≤ n) (hB : 0 < B) (hE : 0 < E)
    (hR : 0 < R) (hscale : R^2 = B/E) (hb₁ : B ≤ b) (hb₂ : (b : ℝ) ≤ 2*B)
    (hd₁ : E ≤ d) (hd₂ : (d : ℝ) ≤ 2*E) (hwidth : |sourceTangential R y b d| ≤ t) :
    |sourceTiltNormal j R y b d u v| ≤ 64/X + j*t^6 := by
  apply (abs_add_le _ _).trans
  apply add_le_add (source_normal_width n b d u v η hs hX hn hB hE hR hscale hb₁ hb₂ hd₁ hd₂)
  rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hwidth 6) (Nat.cast_nonneg _)

end
end E365M1
