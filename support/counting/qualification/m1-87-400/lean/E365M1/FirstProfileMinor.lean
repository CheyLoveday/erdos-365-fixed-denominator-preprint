import E365M1.SourceClassMinor
import E365M1.Strip
import PaperProofs.GenericCoarse
import Mathlib.Tactic.FinCases

/-! The first supplementary proper rectangle on the (4,2) shape. The nine
columns are precisely the full (2,2) rectangle. -/
namespace E365M1
open P0365Subquarter
open scoped BigOperators
noncomputable section

private theorem strip_mesh_range (ψ : ℝ) (hlo : 49/125 ≤ ψ) (hhi : ψ ≤ 197/500) :
    1/6 ≤ mesh ψ ∧ mesh ψ ≤ 1/5 := by
  have h := mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ ψ+197/500-2/3 by linarith)
  have hs := sq_nonneg (ψ-1/3)
  unfold mesh
  constructor <;> nlinarith

/-- The nine smallest admissible Taylor weights in this strip sum to
22μ+2. The injection may select any nine modes in the truncated expansion. -/
theorem supplement_nine_weights (μ : ℝ) (hlo : 1/6 ≤ μ) (hhi : μ ≤ 1/5)
    (f : Fin 9 → Fin 10 × Fin 8) (hf : Function.Injective f) :
    22*μ+2 ≤ ∑ l, (μ*(f l).1.val+(f l).2.val) := by
  classical
  let deficit (t : Fin 10 × Fin 8) : ℝ :=
    if t.2.val = 0 ∧ t.1.val ≤ 6 then 1+μ-μ*t.1.val
    else if t.2.val = 1 ∧ t.1.val = 0 then μ else 0
  have hterm (t : Fin 10 × Fin 8) : 1+μ ≤ μ*t.1.val+t.2.val+deficit t := by
    rcases t with ⟨i,j⟩
    simp only [deficit]
    split_ifs with h0 h1
    · rw [h0.1]; push_cast; linarith
    · rw [h1.1,h1.2]; push_cast; linarith
    · by_cases hz : j.val = 0
      · have hi : 7 ≤ i.val := by omega
        have hi' : (7 : ℝ) ≤ i.val := by exact_mod_cast hi
        rw [hz]; push_cast
        nlinarith [mul_nonneg (sub_nonneg.mpr hi') (by linarith : 0 ≤ μ)]
      · by_cases hj : j.val = 1
        · have hi : 1 ≤ i.val := by omega
          have hi' : (1 : ℝ) ≤ i.val := by exact_mod_cast hi
          rw [hj]; push_cast
          nlinarith [mul_nonneg (sub_nonneg.mpr hi') (by linarith : 0 ≤ μ)]
        · have hj' : (2 : ℝ) ≤ j.val := by exact_mod_cast (show 2 ≤ j.val by omega)
          nlinarith [mul_nonneg (show 0 ≤ μ by linarith) (Nat.cast_nonneg (α := ℝ) i.val)]
  have hnon (t : Fin 10 × Fin 8) : 0 ≤ deficit t := by
    dsimp [deficit]
    split_ifs with h0 h1
    · have hi : (t.1.val : ℝ) ≤ 6 := by exact_mod_cast h0.2
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (by linarith : 0 ≤ μ)]
    · linarith
    · exact le_rfl
  have htotal : ∑ t, deficit t = 7-13*μ := by
    rw [Fintype.sum_prod_type]
    norm_num [deficit, Fin.sum_univ_succ] <;> ring
  have hsub : (∑ l, deficit (f l)) ≤ ∑ t, deficit t := by
    rw [← Finset.sum_image hf.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ => hnon t)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hterm (f l))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hsum
  rw [htotal] at hsub
  rw [Finset.sum_add_distrib]
  linarith

def supplementI (j : Fin 9) : ℕ := j.val/3
def supplementJ (j : Fin 9) : ℕ := j.val%3

def Supplement42RankDrop : Prop :=
  ∀ (lo hi : ℝ) (_hlo : 0 < lo), ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
    ∀ (X ψ τ R y : ℝ) (F : SourcePolynomial) (p : ℕ) (b d u v : Fin 9 → ℕ),
      1 ≤ X → 49/125 ≤ ψ → ψ ≤ 197/500 → 0 ≤ τ → 0 < R → y ∈ Set.Icc lo hi →
      F ≠ 0 → (∀ e ∈ F.support, e 0 ≤ 4 ∧ e 1 ≤ 2) →
      p.Prime → (∀ i, 0 < d i) → (∀ i, 0 < u i) →
      (∀ i, polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0) →
      (∀ i, goodSourcePrime F (b i) (d i) (u i) (v i) p) →
      (∀ i j, sourceReduction (b i) (d i) (u i) (v i) p =
        sourceReduction (b j) (d j) (u j) (v j) p) →
      (∀ i, |sourceTangential R y (b i) (d i)| ≤ X^(-(τ*mesh ψ)) ∧
        |sourceTangential R y (b i) (d i)| ≤ δ) →
      (∀ k : Fin 3, ∀ i, |sourceTiltNormal k.val R y (b i) (d i) (u i) (v i)| ≤ X^(-τ) ∧
        |sourceTiltNormal k.val R y (b i) (d i) (u i) (v i)| ≤ δ/2) →
      ‖∏ i, (d i : ℂ)^2*(u i : ℂ)^2‖ * ‖∏ j, (R : ℂ)^(2*supplementI j+3*supplementJ j)‖ *
        (K*X^(-(τ*(22*mesh ψ+2)))) < (p : ℝ)^36 →
      (Matrix.of fun i j => rectangleRow 2 2 (b i) (d i) (u i) (v i) (supplementI j) (supplementJ j)).det = 0

/-- This selection uses the same nine rows for the real and modular
estimates. Only explicit widths and scalar clearance remain in the box. -/
theorem supplement_42_actual_rank_drop : Supplement42RankDrop := by
  intro lo hi hlo
  obtain ⟨δ,K,hδ,hK,H⟩ := uniform_original_source_minor 4 2 10 9 8 (by decide)
    CertifiedJetShape.shape42 supplementI supplementJ lo hi hlo
  refine ⟨δ,K,hδ,hK,?_⟩
  intro X ψ τ R y F p b d u v hX hψ₁ hψ₂ hτ hR hy hF hrect hp hd hu hzero hg hres htan hnor hgap
  obtain ⟨hm₁,hm₂⟩ := strip_mesh_range ψ hψ₁ hψ₂
  have hW : 0 ≤ τ*(22*mesh ψ+2) := mul_nonneg hτ (by linarith)
  have hcut : τ*(22*mesh ψ+2) ≤ τ*(8 : ℕ) :=
    mul_le_mul_of_nonneg_left (by norm_num; linarith) hτ
  have hweight (f : Fin 9 → Fin 10 × Fin 8) (hf : Function.Injective f) :
      τ*(22*mesh ψ+2) ≤ ∑ l, (τ*mesh ψ*(f l).1.val + τ*(f l).2.val) := by
    have h := mul_le_mul_of_nonneg_left (supplement_nine_weights (mesh ψ) hm₁ hm₂ f hf) hτ
    simpa only [Finset.mul_sum, mul_add, ← mul_assoc] using h
  have he := H X (τ*mesh ψ) τ (τ*(22*mesh ψ+2)) R y F b d u v hX
    (mul_nonneg hτ (by linarith)) hτ hW hcut hR hy hF hrect hzero htan hnor hweight
  apply smooth_scaled_rectangle_minor_vanishes (by decide) F p 2 2 hp R (by exact_mod_cast hR.ne')
    b d u v supplementI supplementJ (by decide) (by decide) hd hu hzero hg hres
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_lt hgap


def Supplement42ClassRelation : Prop :=
  ∀ (lo hi : ℝ) (_hlo : 0 < lo), ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
    ∀ (X ψ τ R y L : ℝ) (F : SourcePolynomial) (p : ℕ) (S : Finset ℕ)
      (b d u v : ℕ → ℕ), 1 ≤ X → 49/125 ≤ ψ → ψ ≤ 197/500 → 0 ≤ τ → 0 < R →
      y ∈ Set.Icc lo hi → F ≠ 0 → (∀ e ∈ F.support, e 0 ≤ 4 ∧ e 1 ≤ 2) →
      p.Prime → (∀ n ∈ S, 0 < d n ∧ 0 < u n) →
      (∀ n ∈ S, polynomialValue F (sourcePoint (b n) (d n) (u n) (v n)) = 0) →
      (∀ n ∈ S, goodSourcePrime F (b n) (d n) (u n) (v n) p) →
      (∀ n ∈ S, ∀ m ∈ S, sourceReduction (b n) (d n) (u n) (v n) p =
        sourceReduction (b m) (d m) (u m) (v m) p) →
      (∀ n ∈ S, |sourceTangential R y (b n) (d n)| ≤ X^(-(τ*mesh ψ)) ∧
        |sourceTangential R y (b n) (d n)| ≤ δ) →
      (∀ k : Fin 3, ∀ n ∈ S, |sourceTiltNormal k.val R y (b n) (d n) (u n) (v n)| ≤ X^(-τ) ∧
        |sourceTiltNormal k.val R y (b n) (d n) (u n) (v n)| ≤ δ/2) →
      (∀ f : Fin 9 → S, ‖∏ i, (d (f i) : ℂ)^2*(u (f i) : ℂ)^2‖ *
        ‖∏ j, (R : ℂ)^(2*supplementI j+3*supplementJ j)‖ *
        (K*X^(-(τ*(22*mesh ψ+2)))) < (p : ℝ)^36) →
      1 ≤ L → (∀ n ∈ S, ∀ j, |(rectangleRow 2 2 (b n) (d n) (u n) (v n)
        (supplementI j) (supplementJ j) : ℝ)| ≤ L) →
      ∃ c : Fin 9 → ℤ, c ≠ 0 ∧ (∀ j, |(c j : ℝ)| ≤ 40320*L^8) ∧ ∀ n ∈ S,
        ∑ j, rectangleRow 2 2 (b n) (d n) (u n) (v n) (supplementI j) (supplementJ j)*c j = 0

/-- The proper comparison supplies one bounded nonzero integer relation
on the entire original class, with all nine coefficients shared. -/
theorem supplement_42_actual_class_relation : Supplement42ClassRelation := by
  intro lo hi hlo
  obtain ⟨δ,K,hδ,hK,H⟩ := supplement_42_actual_rank_drop lo hi hlo
  refine ⟨δ,K,hδ,hK,?_⟩
  intro X ψ τ R y L F p S b d u v hX hψ₁ hψ₂ hτ hR hy hF hrect hp hpos hzero hg hres
    htan hnor hgap hL hrow
  let rows (s : S) (j : Fin 9) := rectangleRow 2 2 (b s) (d s) (u s) (v s)
    (supplementI j) (supplementJ j)
  have hminor (f : Fin 9 → S) : (Matrix.of (fun i j => rows (f i) j)).det = 0 :=
    H X ψ τ R y F p (fun i => b (f i)) (fun i => d (f i)) (fun i => u (f i))
      (fun i => v (f i)) hX hψ₁ hψ₂ hτ hR hy hF hrect hp
      (fun i => (hpos _ (f i).property).1) (fun i => (hpos _ (f i).property).2)
      (fun i => hzero _ (f i).property) (fun i => hg _ (f i).property)
      (fun i j => hres _ (f i).property _ (f j).property)
      (fun i => htan _ (f i).property) (fun k i => hnor k _ (f i).property) (hgap f)
  obtain ⟨c,hc,hbound,hrel⟩ := generic_bounded_integer_relation 9 (by decide) S rows L hL
    (fun s j => hrow _ s.property j) hminor
  refine ⟨c,hc,?_,fun n hn => hrel ⟨n,hn⟩⟩
  intro j
  convert hbound j using 1 <;> norm_num [Nat.factorial]

end
end E365M1
