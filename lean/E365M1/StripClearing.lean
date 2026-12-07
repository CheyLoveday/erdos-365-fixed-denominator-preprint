import E365M1.FirstProfileMinor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The nine-column clearing factor and strict comparison follow from
the canonical dyadic box and the chosen good prime scale. -/
namespace E365M1
open P0365Subquarter Filter
noncomputable section

private theorem source_row_clearing {X ψ B E R : ℝ} {n b d u v : ℕ}
    (hX : 1 ≤ X) (hB : 0 < B) (hE : 0 < E) (hR : 0 < R)
    (hscale : R^2 = B/E) (hBE : B*E = X^ψ)
    (hp : PairSource n b d u v) (hb : actualRealBox X B E n b d) :
    (d : ℝ)^2*(u : ℝ)^2*R^5 ≤ 8*X^(1-ψ/2) := by
  have hx := zero_lt_one.trans_le hX
  have hRE : R^2*E=B := (eq_div_iff hE.ne').mp hscale
  have hs : R*E=X^(ψ/2) := by
    apply (sq_eq_sq₀ (mul_nonneg hR.le hE.le) (Real.rpow_nonneg hx.le _)).mp
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
    calc
      (R*E)^2 = (R^2*E)*E := by ring
      _ = X^ψ := by rw [hRE,hBE]
  have hn : (b : ℝ)^3*(u : ℝ)^2=n := by exact_mod_cast hp.2.2.2.2.2.2.1.symm
  have hBu : B^3*(u : ℝ)^2 ≤ 2*X :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB.le hb.2.2.1 3) (sq_nonneg _)).trans
      (hn.trans_le hb.2.1)
  have bound : ((d : ℝ)^2*(u : ℝ)^2*R^5)*(R*E) ≤ 8*X := by
    calc
      _ = (d : ℝ)^2*((u : ℝ)^2*R^6*E) := by ring
      _ ≤ (2*E)^2*((u : ℝ)^2*R^6*E) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hb.2.2.2.2.2 _) (by positivity)
      _ = 4*((R^2*E)^3*(u : ℝ)^2) := by ring
      _ ≤ 8*X := by rw [hRE]; linarith
  have h := (le_div_iff₀ (mul_pos hR hE)).mpr bound
  rw [hs] at h
  simpa only [Real.rpow_sub hx, Real.rpow_one, mul_div_assoc] using h

theorem actual_strip_clearing (X ψ B E R : ℝ) (n b d u v : Fin 9 → ℕ)
    (hX : 1 ≤ X) (hB : 0 < B) (hE : 0 < E) (hR : 0 < R)
    (hscale : R^2 = B/E) (hBE : B*E = X^ψ)
    (hs : ∀ i, PairSource (n i) (b i) (d i) (u i) (v i))
    (hb : ∀ i, actualRealBox X B E (n i) (b i) (d i)) :
    ‖∏ i, (d i : ℂ)^2*(u i : ℂ)^2‖ * ‖∏ j, (R : ℂ)^(2*supplementI j+3*supplementJ j)‖ ≤
      8^9*X^(9*(1-ψ/2)) := by
  have hsum : ∑ j : Fin 9, (2*supplementI j+3*supplementJ j) = 45 := by decide
  have hprod : R^45 = ∏ _ : Fin 9, R^5 := by simp [← pow_mul]
  simp only [Complex.norm_prod, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_of_nonneg hR.le]
  rw [Finset.prod_pow_eq_pow_sum,hsum,hprod,← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ _i : Fin 9, (8*X^(1-ψ/2)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      exact fun i _ => source_row_clearing hX hB hE hR hscale hBE (hs i) (hb i)
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
      rw [← Real.rpow_mul_natCast (zero_le_one.trans hX)]
      congr 2
      push_cast
      ring

/-- The inequality against p^36 is strict for all sufficiently large boxes
on the entire closed supplementary strip. It uses the original numerators
and denominators and keeps a fixed positive saving in the label exponent. -/
theorem actual_strip_prime_clearance (K : ℝ) (hK : 0 < K) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ (X ψ B E R : ℝ) (p : ℕ) (n b d u v : Fin 9 → ℕ),
      X₀ ≤ X → 49/125 ≤ ψ → ψ ≤ 197/500 → 0 < B → 0 < E → 0 < R →
      R^2 = B/E → B*E = X^ψ → X^(exponent-mesh ψ-1/10000) ≤ p →
      (∀ i, PairSource (n i) (b i) (d i) (u i) (v i)) →
      (∀ i, actualRealBox X B E (n i) (b i) (d i)) →
      ‖∏ i, (d i : ℂ)^2*(u i : ℂ)^2‖ * ‖∏ j, (R : ℂ)^(2*supplementI j+3*supplementJ j)‖ *
        (K*X^(-((999/1000)*(22*mesh ψ+2)))) < (p : ℝ)^36 := by
  obtain ⟨a,ha⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100))
    ((8 : ℝ)^9*K+1)
  refine ⟨max 1 a,le_max_left _ _,?_⟩
  intro X ψ B E R p n b d u v hX hlo hhi hB hE hR hscale hBE hp hs hb
  have hx := (le_max_left _ _).trans hX
  have hx₀ := zero_lt_one.trans_le hx
  have hfac : (8 : ℝ)^9*K < X^(1/100 : ℝ) := by linarith [ha X ((le_max_right _ _).trans hX)]
  let C := 9*(1-ψ/2)
  let W := (999/1000)*(22*mesh ψ+2)
  let P := exponent-mesh ψ-1/10000
  have hcert := (supplement_exponent ψ hlo hhi).1
  have hbase := (add_le_add (le_refl (mesh ψ)) (le_max_right 0 ((9*(2-ψ)/2-(22*mesh ψ+2))/36))).trans hcert
  have hm : mesh ψ ≤ 1/5 := by unfold mesh; nlinarith [sq_nonneg (ψ-1/3)]
  have hslack : 1/100+(C+ -W) ≤ P*36 := by dsimp [C,W,P,exponent]; linarith only [hbase,hm]
  have hc := actual_strip_clearing X ψ B E R n b d u v hx hB hE hR hscale hBE hs hb
  calc
    _ ≤ (8^9*X^C)*(K*X^(-W)) := mul_le_mul_of_nonneg_right hc
      (mul_nonneg hK.le (Real.rpow_nonneg hx₀.le _))
    _ = (8^9*K)*X^(C+ -W) := by rw [Real.rpow_add hx₀]; ring
    _ < X^(1/100 : ℝ)*X^(C+ -W) := mul_lt_mul_of_pos_right hfac (Real.rpow_pos_of_pos hx₀ _)
    _ = X^((1/100)+(C+ -W)) := (Real.rpow_add hx₀ _ _).symm
    _ ≤ X^(P*36) := Real.rpow_le_rpow_of_exponent_le hx hslack
    _ = (X^P)^36 := by simpa using Real.rpow_mul_natCast hx₀.le P 36
    _ ≤ (p : ℝ)^36 := pow_le_pow_left₀ (Real.rpow_nonneg hx₀.le _) hp _

end
end E365M1
