import E365M1.TiltPolynomialChart
import E365M1.CompactTiltParameters

/-! One chart, integer tilt and tangent multiplicity for every column
in the same class. Compactness gives a uniform positive lower radius and
one Cauchy bound over the original normalized coefficients and seeds. -/
namespace E365M1
open Metric Set Polynomial
open scoped NNReal BigOperators
noncomputable section

def CommonSectionChart {r q h : ℕ} (I J : Fin h → ℕ) (cutoff : ℕ) (δ B : ℝ)
    (p : TiltParameters r q) (k : Fin (q+1)) : Prop :=
  (∀ z x : ℂ, ‖z‖ < δ → ‖x‖ ≤ δ → (tiltedSourceFamily k.val p z).eval x ≠ 0) ∨
  ∃ m : ℕ, 0 < m ∧ m ≤ cutoff ∧ ∀ l : Fin h, ∃ R : ℝ≥0, 2*δ ≤ (R : ℝ) ∧
    ∃ g : ℂ → Coefficients m, ∃ a : ℕ → Coefficients m,
      (∀ n, ‖a n‖ ≤ B/(R : ℝ)^n) ∧ ∀ z : ℂ, ‖z‖ < δ →
        (∀ d : ℕ, ‖g z - ∑ n ∈ Finset.range d, z^n • a n‖ ≤
          B*(‖z‖/(R : ℝ))^d/(1-‖z‖/(R : ℝ))) ∧
        ∀ x : ℂ, ‖x‖ ≤ δ → (tiltedSourceFamily k.val p z).eval x = 0 →
          (coefficientPolynomial m (g z)).eval x =
            (tiltedSourceSection k.val (I l) (J l) p z).eval x

private theorem near_common_sections (r q h cutoff : ℕ)
    (hs : CertifiedJetShape ((r+1)*(q+1)) q cutoff) (I J : Fin h → ℕ)
    (c : TiltParameters r q) (hc : c.1 ≠ 0) (hy : c.2 ≠ 0) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ B₀ : ℝ, ∃ k : Fin (q+1), ∀ p, dist p c < R₀ →
      ∀ δ B : ℝ, 0 < δ → δ ≤ R₀ → B₀ ≤ B → CommonSectionChart I J cutoff δ B p k := by
  classical
  obtain ⟨k,hk⟩ := positive_seed_source_charts r q cutoff hs c hc hy
  rcases hk with ⟨R,hR,he⟩ | ⟨m,hm,hmcut,hs⟩
  · refine ⟨R/2,half_pos hR,1,k,?_⟩
    intro p hp δ B hδ hδR hB
    left
    intro z x hz hx
    exact he p z x (by linarith) (by linarith) (by linarith)
  · have hsec (l : Fin h) := hs (I l) (J l)
    change ∀ l : Fin h, SourceSectionTaylorChart c k.val m (I l) (J l) at hsec
    unfold SourceSectionTaylorChart at hsec
    choose R hR C hC g a H using hsec
    let lower := insert 1 (Finset.univ.image (fun l : Fin h => (R l : ℝ)/2))
    let upper := insert 1 (Finset.univ.image C)
    have hlow : lower.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
    have hupp : upper.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
    let R₀ := lower.min' hlow
    let B₀ := upper.max' hupp
    have hR₀ : 0 < R₀ := by
      rcases Finset.mem_insert.mp (lower.min'_mem hlow) with he | he
      · change 0 < lower.min' hlow
        rw [he]; norm_num
      · obtain ⟨l,_,hl⟩ := Finset.mem_image.mp he
        rw [show R₀ = (R l : ℝ)/2 from hl.symm]
        exact half_pos (hR l)
    refine ⟨R₀,hR₀,B₀,k,?_⟩
    intro p hp δ B hδ hδR hB
    right
    refine ⟨m,hm,hmcut,?_⟩
    intro l
    have hRl : R₀ ≤ (R l : ℝ)/2 := lower.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
    have hBl : C l ≤ B := (upper.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ l)))).trans hB
    have hRad : 0 < (R l : ℝ) := hR l
    let p' : closedBall c (R l : ℝ) := ⟨p, mem_closedBall.mpr (by linarith)⟩
    have HH := H l p'
    refine ⟨R l,by linarith,g l p,a l p',?_,?_⟩
    · intro n
      exact (HH.1 n).trans (div_le_div_of_nonneg_right hBl (pow_nonneg hRad.le _))
    · intro z hz
      have hzR : ‖z‖ < (R l : ℝ) := by linarith
      obtain ⟨tail,values⟩ := HH.2 z hzR
      constructor
      · intro d
        apply (tail d).trans
        apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBl (by positivity))
        linarith [(div_lt_one hRad).mpr hzR]
      · intro x hx hzero
        exact values x (by linarith) hzero

/-- A single positive chart radius and Cauchy bound work for every
parameter in the compact coefficient sphere and seed interval, and all
columns share the chosen tilt and root multiplicity. -/
theorem common_source_charts_on_compact (r q h cutoff : ℕ)
    (hs : CertifiedJetShape ((r+1)*(q+1)) q cutoff) (I J : Fin h → ℕ)
    (lo hi : ℝ) (hlo : 0 < lo) :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧ ∀ p ∈ tiltParameterSet r q lo hi,
      ∃ k : Fin (q+1), CommonSectionChart I J cutoff δ B p k := by
  classical
  let K := tiltParameterSet r q lo hi
  have existsAt (c : K) := near_common_sections r q h cutoff hs I J c.val (by
    intro hz
    have hh := c.property.1
    change dist c.val.1 0 = 1 at hh
    simp [hz] at hh) (hlo.trans_le c.property.2.1).ne'
  choose R hR C k H using existsAt
  obtain ⟨centers,δ,B,hδ,hB,hbounds,hcover⟩ := uniform_tilt_parameter_cover r q lo hi R C hR
  refine ⟨δ,B,hδ,hB,?_⟩
  intro p hp
  obtain ⟨c,hc,hclose⟩ := hcover p hp
  obtain ⟨hr,hcB⟩ := hbounds c hc
  exact ⟨k c,H c p (by linarith [hR c]) δ B hδ (by linarith) hcB⟩

end
end E365M1
