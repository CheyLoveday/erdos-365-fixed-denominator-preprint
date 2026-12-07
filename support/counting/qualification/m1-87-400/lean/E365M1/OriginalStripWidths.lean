import E365M1.OriginalGrid
import E365M1.TiltSourceRows
import E365M1.Strip
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! On the supplementary strip, the original interval and signed source
equation imply the widths used by the compact tilted charts. -/
namespace E365M1
open P0365Subquarter Filter
noncomputable section

def gridSeed (M j : ℕ) : ℝ := Real.sqrt (gridLeft M j)

private theorem grid_seed_range (M j : ℕ) (hM : 0 < M) (hj : j ∈ Finset.range (3*M+1)) :
    1/2 ≤ gridLeft M j ∧ gridLeft M j ≤ 2 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hJ : (j : ℝ) ≤ 3*(M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  unfold gridLeft
  constructor
  · linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) j) (by positivity : (0 : ℝ) ≤ 2*M)]
  · have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2*M)).mpr
      (show (j : ℝ) ≤ (3/2)*(2*M) by linarith)
    linarith

theorem original_grid_tangential_width (B E R : ℝ) (M j b d : ℕ)
    (hB : 0 < B) (hE : 0 < E) (hR : 0 < R) (hscale : R^2 = B/E)
    (hM : 0 < M) (hj : j ∈ Finset.range (3*M+1))
    (hI : actualDirectInterval (sourceGridLeft B E M j) M b d) :
    gridSeed M j ∈ Set.Icc (1/2 : ℝ) 2 ∧ |sourceTangential R (gridSeed M j) b d| ≤ 2/M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨hl,hu⟩ := grid_seed_range M j hM hj
  let a := gridLeft M j
  let s := (b : ℝ)/d/R^2
  have hlo : a ≤ s := by
    apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
    simpa [a, hscale, sourceGridLeft, mul_comm] using hI.1
  have hhi : s ≤ a*(1+1/M) := by
    apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
    simpa [a,hscale,sourceGridLeft,mul_assoc,mul_comm,mul_left_comm] using hI.2
  have ha : 0 ≤ a := by change 0 ≤ gridLeft M j; linarith
  have hsa := Real.sqrt_le_sqrt hlo
  have hya := Real.sq_sqrt ha
  have hws := Real.sq_sqrt (ha.trans hlo)
  have hsy : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hy₁ : 1/2 ≤ Real.sqrt a := by
    by_contra! hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc.le) (show 0 ≤ 1/2+Real.sqrt a by positivity),
      show 1/2 ≤ a from hl]
  have hy₂ : Real.sqrt a ≤ 2 := by nlinarith [show a ≤ 2 from hu]
  refine ⟨⟨hy₁,hy₂⟩,?_⟩
  change |Real.sqrt s - Real.sqrt a| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr hsa)]
  have hprod := mul_nonneg (sub_nonneg.mpr hsa)
    (show 0 ≤ Real.sqrt s+Real.sqrt a-1 by linarith)
  have har := div_le_div_of_nonneg_right (show a ≤ 2 from hu) hMr.le
  rw [mul_add, mul_one, mul_one_div] at hhi
  nlinarith

private theorem absorb_power {X C a b κ : ℝ} (hX : 1 ≤ X) (hc : C ≤ X^κ)
    (he : κ+a ≤ b) : C*X^a ≤ X^b := by
  calc
    _ ≤ X^κ*X^a := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (zero_le_one.trans hX) _)
    _ = X^(κ+a) := (Real.rpow_add (zero_lt_one.trans_le hX) _ _).symm
    _ ≤ X^b := Real.rpow_le_rpow_of_exponent_le hX he

/-- One shell threshold precedes the box, grid interval, sign and original
source. It supplies the two widths of the nine-column comparison. -/
theorem actual_strip_source_widths (δ : ℝ) (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ (X ψ B E R : ℝ) (M j n b d u v : ℕ) (η : ℤ),
      X₀ ≤ X → 1/6 ≤ mesh ψ → 0 < B → 0 < E → 0 < R → R^2 = B/E →
      X^(mesh ψ) ≤ M → j ∈ Finset.range (3*M+1) →
      OrientedSource n b d u v η → actualRealBox X B E n b d →
      actualDirectInterval (sourceGridLeft B E M j) M b d →
      gridSeed M j ∈ Set.Icc (1/2 : ℝ) 2 ∧
      (|sourceTangential R (gridSeed M j) b d| ≤ X^(-((999/1000)*mesh ψ)) ∧
        |sourceTangential R (gridSeed M j) b d| ≤ δ) ∧
      ∀ k : Fin 3, |sourceTiltNormal k.val R (gridSeed M j) b d u v| ≤ X^(-(999/1000 : ℝ)) ∧
        |sourceTiltNormal k.val R (gridSeed M j) b d u v| ≤ δ/2 := by
  obtain ⟨a,ha⟩ := tendsto_atTop_atTop.mp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/6000)) (max 192 (2/δ))
  refine ⟨max 1 a,le_max_left _ _,?_⟩
  intro X ψ B E R M j n b d u v η hX hm hB hE hR hscale hM hj hs hbox hI
  have hx : 1 ≤ X := (le_max_left _ _).trans hX
  have hx₀ := zero_lt_one.trans_le hx
  have hκ := ha X ((le_max_right _ _).trans hX)
  have h192 : (192 : ℝ) ≤ X^(1/6000 : ℝ) := (le_max_left _ _).trans hκ
  have hinv : X^(-(1/6000 : ℝ)) ≤ δ/2 := by
    rw [Real.rpow_neg hx₀.le, ← one_div]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hx₀ _)).mpr
    have hc := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hκ)
    nlinarith
  have hMpos : (0 : ℝ) < M := (Real.rpow_pos_of_pos hx₀ _).trans_le hM
  obtain ⟨hseed,hang⟩ := original_grid_tangential_width B E R M j b d hB hE hR hscale
    (by exact_mod_cast hMpos) hj hI
  have ht : |sourceTangential R (gridSeed M j) b d| ≤ 2*X^(-(mesh ψ)) := by
    rw [Real.rpow_neg hx₀.le, ← div_eq_mul_inv]
    exact hang.trans (div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hx₀ _) hM)
  have htan := ht.trans (absorb_power hx (show (2 : ℝ) ≤ X^(1/6000 : ℝ) by linarith)
    (show 1/6000 - mesh ψ ≤ -((999/1000)*mesh ψ) by linarith))
  have hsmall := Real.rpow_le_rpow_of_exponent_le hx
    (show -((999/1000)*mesh ψ) ≤ -(1/6000) by linarith)
  refine ⟨hseed,⟨htan, (htan.trans hsmall).trans (hinv.trans (by linarith))⟩,?_⟩
  intro k
  have hraw := actual_tilted_normal_width k.val n b d u v η hs hx₀ hbox.1 hB hE hR hscale
    hbox.2.2.1 hbox.2.2.2.1 hbox.2.2.2.2.1 hbox.2.2.2.2.2 ht
  have hpow : (2*X^(-(mesh ψ)))^6 ≤ 64*X^(-(1 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hx₀.le]
    norm_num only [Nat.cast_ofNat, show (2 : ℝ)^6 = 64 by norm_num]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by norm_num)
  have hk : (k.val : ℝ) ≤ 2 := by exact_mod_cast (show k.val ≤ 2 by omega)
  have hnorm : |sourceTiltNormal k.val R (gridSeed M j) b d u v| ≤ 192*X^(-(1 : ℝ)) := by
    apply hraw.trans
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    have := mul_le_mul hk hpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hN := hnorm.trans (absorb_power hx h192 (by norm_num : (1/6000 : ℝ) + -1 ≤ -(999/1000)))
  exact ⟨hN,hN.trans ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num :
    -(999/1000 : ℝ) ≤ -(1/6000))).trans hinv)⟩

end
end E365M1
