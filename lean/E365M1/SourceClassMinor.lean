import E365M1.CommonSourceCharts
import E365M1.TiltSourceRows
import E365M1.TaylorEvaluation

/-! The real determinant estimate on actual assigned rows. The constant
precedes the factor, its scale, its seed and the source tuple. -/
namespace E365M1
open P0365Subquarter
open scoped BigOperators
noncomputable section

private theorem cauchy_bound_shrink {r R B t : ℝ} (hr : 0 < r) (hle : r ≤ R) (hB : 0 ≤ B)
    (ht : 0 ≤ t) (hhalf : t/r ≤ 1/2) (d : ℕ) :
    B*(t/R)^d/(1-t/R) ≤ B*(t/r)^d/(1-t/r) := by
  have h := div_le_div_of_nonneg_left ht hr hle
  apply div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg ht (hr.le.trans hle)) h _) hB)
    (by linarith) (by linarith)

def UniformOriginalSourceMinor : Prop :=
  ∀ (r q cutoff h d : ℕ) (_hh : 0 < h) (_hs : CertifiedJetShape ((r+1)*(q+1)) q cutoff)
    (I J : Fin h → ℕ) (lo hi : ℝ) (_hlo : 0 < lo),
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ (X μ ω W R y : ℝ) (F : SourcePolynomial)
      (b den u v : Fin h → ℕ),
      1 ≤ X → 0 ≤ μ → 0 ≤ ω → 0 ≤ W → W ≤ ω*d → 0 < R → y ∈ Set.Icc lo hi →
      F ≠ 0 → (∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q) →
      (∀ i, polynomialValue F (sourcePoint (b i) (den i) (u i) (v i)) = 0) →
      (∀ i, |sourceTangential R y (b i) (den i)| ≤ X^(-μ) ∧
        |sourceTangential R y (b i) (den i)| ≤ δ) →
      (∀ k : Fin (q+1), ∀ i, |sourceTiltNormal k.val R y (b i) (den i) (u i) (v i)| ≤ X^(-ω) ∧
        |sourceTiltNormal k.val R y (b i) (den i) (u i) (v i)| ≤ δ/2) →
      (∀ f : Fin h → Fin cutoff × Fin d, Function.Injective f →
        W ≤ ∑ i, (μ*(f i).1.val+ω*(f i).2.val)) →
      ‖(scaledRectangleMatrix (R : ℂ) b den u v I J).det‖ ≤ K*X^(-W)

/-- Uniform upper bound for every specified square minor on the original
rational zeros. Its hypotheses on the widths and the weight sum are
numeric inequalities on those very rows and the fixed rectangle. -/
theorem uniform_original_source_minor : UniformOriginalSourceMinor := by
  intro r q cutoff h d hh hs I J lo hi hlo
  classical
  obtain ⟨δ,B,hδ,hB,H⟩ := common_source_charts_on_compact r q h cutoff hs I J lo hi hlo
  let coeffBounds := insert 1 ((Finset.range d).image (fun n => B/δ^n))
  have hAs : coeffBounds.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let A := coeffBounds.max' hAs
  have hA : 1 ≤ A := coeffBounds.le_max' _ (Finset.mem_insert_self _ _)
  let pref (m : ℕ) := (Fintype.card ((Fin m × Fin d) ⊕ Fin h) : ℝ)^h *
    h.factorial * (A*max 1 ((m : ℝ)*(2*B/δ^d)))^h
  let constants := insert 1 ((Finset.range (cutoff+1)).image pref)
  have hKs : constants.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let K := constants.max' hKs
  have hK : 1 ≤ K := constants.le_max' _ (Finset.mem_insert_self _ _)
  refine ⟨δ,K,hδ,zero_lt_one.trans_le hK,?_⟩
  intro X μ ω W R y F b den u v hX hμ hω hW hd hR hy hF hrect hzero htan hnor hw
  let p := sourceTiltParameter r q F R y
  obtain ⟨k,hk⟩ := H p (normalized_source_parameter_mem r q F R y lo hi hF hrect hR hy)
  let x (i : Fin h) : ℂ := sourceTangential R y (b i) (den i)
  let z (i : Fin h) : ℂ := sourceTiltNormal k.val R y (b i) (den i) (u i) (v i)
  have hx (i : Fin h) : ‖x i‖ ≤ X^(-μ) ∧ ‖x i‖ ≤ δ := by simpa [x] using htan i
  have hz (i : Fin h) : ‖z i‖ ≤ X^(-ω) ∧ ‖z i‖ ≤ δ/2 := by simpa [z] using hnor k i
  have hzlt (i : Fin h) : ‖z i‖ < δ := (hz i).2.trans_lt (by linarith)
  have hhalf (i : Fin h) : ‖z i‖/δ ≤ 1/2 := (div_le_iff₀ hδ).mpr (by linarith [(hz i).2])
  have hroot (i : Fin h) : (tiltedSourceFamily k.val p (z i)).eval (x i) = 0 :=
    original_rational_zero_on_tilt r q k.val (b i) (den i) (u i) (v i) F hrect R y hR (hzero i)
  rcases hk with he | ⟨m,hm,hmcut,L⟩
  · let i : Fin h := ⟨0,hh⟩
    exact (he (z i) (x i) (hzlt i) (hx i).2 (hroot i)).elim
  · choose rad hrad g a coef rest using L
    have hRj (j : Fin h) : δ ≤ (rad j : ℝ) := by linarith [hrad j]
    have hb (j : Fin h) (n : Fin d) : ‖a j n‖ ≤ A := by
      apply (coef j n).trans
      apply (div_le_div_of_nonneg_left (zero_le_one.trans hB) (pow_pos hδ _)
        (pow_le_pow_left₀ hδ.le (hRj j) _)).trans
      exact coeffBounds.le_max' _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr n.isLt)))
    have heval (i j : Fin h) : (coefficientPolynomial m (g j (z i))).eval (x i) =
        scaledRectangleMatrix R b den u v I J i j := by
      rw [((rest j (z i) (hzlt i)).2 (x i) (hx i).2 (hroot i))]
      exact actual_tilted_section_value r q k.val (I j) (J j) (b i) (den i) (u i) (v i) F R y
    have hcauchy (i j : Fin h) : ‖g j (z i) - ∑ n ∈ Finset.range d, (z i)^n • a j n‖ ≤
        B*(‖z i‖/δ)^d/(1-‖z i‖/δ) :=
      ((rest j (z i) (hzlt i)).1 d).trans
        (cauchy_bound_shrink hδ (hRj j) (zero_le_one.trans hB) (norm_nonneg _) (hhalf i) d)
    have hweight (f : Fin h → Fin m × Fin d) (hf : Function.Injective f) :
        W ≤ ∑ i, (μ*(f i).1.val+ω*(f i).2.val) := by
      let F' (i : Fin h) : Fin cutoff × Fin d := (Fin.castLE hmcut (f i).1, (f i).2)
      apply hw F'
      intro i j hij
      apply hf
      exact Prod.ext (Fin.ext (congrArg (fun a : Fin cutoff × Fin d => a.1.val) hij))
        (congrArg (fun a : Fin cutoff × Fin d => a.2) hij)
    have bound := reduced_taylor_source_minor h m d X μ ω W δ A B R hX hμ hω hW hδ hA
      (zero_le_one.trans hB) hd b den u v I J x z (fun i j => g j (z i)) a
      (fun i => (hx i).1) (fun i => (hz i).1) hhalf hb heval hcauchy hweight
    change ‖(scaledRectangleMatrix R b den u v I J).det‖ ≤ pref m * X^(-W) at bound
    apply bound.trans
    exact mul_le_mul_of_nonneg_right (constants.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hmcut)))))
      (Real.rpow_nonneg (zero_le_one.trans hX) _)

end
end E365M1
