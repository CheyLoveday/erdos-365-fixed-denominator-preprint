import E365M1.SievePrimes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform prime-panel selection at the square-root interval scale, after
removing all prime divisors of the nonzero integer controlling bad reduction. -/

namespace E365M1
open Filter

/-- The retained panel still has the required size and dominates the logarithm
of polynomially bounded values. The fixed exponent `A` can simultaneously
bound the excluded product and the evaluated polynomial. -/
theorem sieve_panel_avoiding_divisors (ε A : ℝ) (hε : 0 < ε) (hA : 0 ≤ A) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X L : ℝ, X₀ ≤ X → X^ε ≤ L →
      ∀ N : ℕ, 0 < N → (N : ℝ) ≤ X^A →
      ∃ s : Finset ℕ, 0 < s.card ∧
        (∀ p ∈ s, p.Prime ∧ Real.sqrt L < (p : ℝ) ∧
          (p : ℝ) ≤ 16 * Real.sqrt L ∧ ¬p ∣ N) ∧
        Real.log 2 * Real.sqrt L / (2 * Real.log (Real.sqrt L)) ≤ (s.card : ℝ) ∧
        2 * (A * Real.log X) ≤ (s.card : ℝ) * Real.log 2 := by
  classical
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨R₀, hR₀, hpanel⟩ := sievePrimes_large
  obtain ⟨R₁, hlogR⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1/2 : ℝ))).bound hln2)
  obtain ⟨X₁, hlogX⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_atTop (show 0 < ε/4 by positivity)).bound
      (show 0 < Real.log 2 / (4 * (A+1)) by positivity))
  let Rmin := max R₀ R₁
  have hRmin : 16 ≤ Rmin := hR₀.trans (le_max_left _ _)
  have hRpos : 0 < Rmin := by linarith
  let Xmin := max 2 (max X₁ (Rmin^(2/ε)))
  refine ⟨Xmin, le_max_left _ _, ?_⟩
  intro X L hX hL N hN hNX
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hLX := (Real.rpow_pos_of_pos hX0 ε).le.trans hL
  let R := Real.sqrt L
  have hRmin' : Rmin ≤ R := by
    have hx : Rmin^(2/ε) ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
    have hx' := Real.rpow_le_rpow (Real.rpow_nonneg hRpos.le _) hx
      (show 0 ≤ ε/2 by positivity)
    rw [← Real.rpow_mul hRpos.le, show (2/ε)*(ε/2) = 1 by field_simp, Real.rpow_one] at hx'
    have h' := Real.rpow_le_rpow (Real.rpow_nonneg hX0.le _) hL (by norm_num : 0 ≤ (1/2 : ℝ))
    rw [← Real.rpow_mul hX0.le, ← Real.sqrt_eq_rpow,
      show ε*(1/2) = ε/2 by ring] at h'
    exact hx'.trans h'
  have hR16 : 16 ≤ R := hRmin.trans hRmin'
  have hR0 : 0 < R := by linarith
  have hlR : 0 < Real.log R := Real.log_pos (by linarith)
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos_of_pos hR0
  let F := Real.log 2 * R / Real.log R
  have hF : Real.sqrt R ≤ F := by
    have h := hlogR R ((le_max_right _ _).trans hRmin')
    change ‖Real.log R‖ ≤ Real.log 2 * ‖R^(1/2 : ℝ)‖ at h
    rw [Real.norm_eq_abs, abs_of_pos hlR, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
      abs_of_pos hsR] at h
    apply (le_div_iff₀ hlR).mpr
    calc
      _ ≤ Real.sqrt R * (Real.log 2 * Real.sqrt R) := mul_le_mul_of_nonneg_left h hsR.le
      _ = Real.log 2 * (Real.sqrt R)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hR0.le]
  have hXR : X^(ε/4) ≤ Real.sqrt R := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hX0.le _) hL
      (by norm_num : 0 ≤ (1/4 : ℝ))
    rw [← Real.rpow_mul hX0.le, show ε*(1/4) = ε/4 by ring] at h
    simpa only [R, Real.sqrt_eq_rpow, ← Real.rpow_mul hLX,
      show (1/2 : ℝ)*(1/2) = 1/4 by norm_num] using h
  have hlogX' := hlogX X ((le_max_left _ _).trans ((le_max_right _ _).trans hX))
  change ‖Real.log X‖ ≤ (Real.log 2 / (4*(A+1))) * ‖X^(ε/4)‖ at hlogX'
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, abs_of_pos hlX, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hX0 _)] at hlogX'
  have hdom : 4*(A*Real.log X) ≤ F * Real.log 2 := by
    have h := (le_div_iff₀ (show 0 < 4*(A+1) by positivity)).mp
      (by simpa only [div_mul_eq_mul_div] using hlogX' :
        Real.log X ≤ Real.log 2 * X^(ε/4) / (4*(A+1)))
    have hf := mul_le_mul_of_nonneg_left (hXR.trans hF) hln2.le
    nlinarith only [h, hf, hlX]
  let P := sievePrimes R
  let bad := P.filter (fun p => p ∣ N)
  let good := P.filter (fun p => ¬p ∣ N)
  have hcards : (bad.card : ℝ) + (good.card : ℝ) = P.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := P) (fun p : ℕ => p ∣ N)
  have hbad : (bad.card : ℝ) * Real.log 2 ≤ A*Real.log X := by
    have h := prime_divisor_panel_bound bad N hN
      (fun p hp => ((mem_sievePrimes hR0.le p).mp (Finset.mem_filter.mp hp).1).1)
      (fun p hp => (Finset.mem_filter.mp hp).2)
    have hb := Real.log_le_log (show (0:ℝ) < N by exact_mod_cast hN) hNX
    rw [Real.log_rpow hX0] at hb
    exact h.trans hb
  have hP : F ≤ (P.card : ℝ) := hpanel R ((le_max_left _ _).trans hRmin')
  have hhalf : F / 2 ≤ (good.card : ℝ) := by
    have hb : (bad.card : ℝ) ≤ F/4 := by
      apply (le_of_mul_le_mul_right _ hln2)
      linarith [hbad, hdom]
    have hf : 0 ≤ F := hsR.le.trans hF
    linarith
  refine ⟨good, ?_, ?_, ?_, ?_⟩
  · have hpos : 0 < (good.card : ℝ) := by linarith [hsR.trans_le hF]
    exact_mod_cast hpos
  · intro p hp
    obtain ⟨hpm, hnot⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp, hlo, hhi⟩ := (mem_sievePrimes hR0.le p).mp hpm
    exact ⟨hp, hlo, hhi, hnot⟩
  · calc
      _ = F/2 := by dsimp [F]; ring
      _ ≤ _ := hhalf
  · have h := mul_le_mul_of_nonneg_right hhalf hln2.le
    linarith

/-- After the polynomial-height exclusions, the only analytic input to this
sieve bound is the off-diagonal correlation estimate on the original interval. -/
theorem square_value_count_with_good_panel (ε A : ℝ) (hε : 0 < ε) (hA : 0 ≤ A) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X L : ℝ, X₀ ≤ X → X^ε ≤ L →
      ∀ (N : ℕ), 0 < N → (N : ℝ) ≤ X^A →
      ∀ (P : Polynomial ℤ) (I S : Finset ℤ) (K : ℝ), S ⊆ I → 0 ≤ K →
      (∀ n ∈ S, P.eval n ≠ 0 ∧ IsSquare (P.eval n) ∧ ((P.eval n).natAbs : ℝ) ≤ X^A) →
      (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
        Real.sqrt L < (p : ℝ) → (p : ℝ) ≤ 16 * Real.sqrt L →
        Real.sqrt L < (q : ℝ) → (q : ℝ) ≤ 16 * Real.sqrt L →
        (¬p ∣ N) → (¬q ∣ N) →
        (∑ n ∈ I, squareCharacter p (P.eval n) * squareCharacter q (P.eval n)) ≤ K) →
      (S.card : ℝ) ≤ 4 * ((I.card : ℝ) /
        (Real.log 2 * Real.sqrt L / (2 * Real.log (Real.sqrt L))) + K) := by
  obtain ⟨X₀, hX₀, hp⟩ := sieve_panel_avoiding_divisors ε A hε hA
  refine ⟨X₀, hX₀, ?_⟩
  intro X L hX hL N hN hNX P I S K hSI hK hS hoff
  obtain ⟨s, hs, hsP, hsize, hlog⟩ := hp X L hX hL N hN hNX
  have hX1 : 1 < X := lt_of_lt_of_le (by norm_num) (hX₀.trans hX)
  have hL1 : 1 < L :=
    (Real.one_lt_rpow hX1 hε).trans_le hL
  have hP' : ∀ p ∈ s, Nat.Prime p := fun p hp => (hsP p hp).1
  have hvalues (n : ℤ) (hn : n ∈ S) : P.eval n ≠ 0 ∧ IsSquare (P.eval n) ∧
      2 * Real.log (P.eval n).natAbs ≤ (s.card : ℝ) * Real.log 2 := by
    obtain ⟨hz, hsq, hbound⟩ := hS n hn
    have hN0 : (0 : ℝ) < (P.eval n).natAbs := by exact_mod_cast Int.natAbs_pos.mpr hz
    have h := Real.log_le_log hN0 hbound
    rw [Real.log_rpow (zero_lt_one.trans hX1)] at h
    exact ⟨hz, hsq, (mul_le_mul_of_nonneg_left h (by norm_num)).trans hlog⟩
  have hcorr (p : ℕ) (hp : p ∈ s) (q : ℕ) (hq : q ∈ s) (hne : p ≠ q) :
      (∑ n ∈ I, squareCharacter p (P.eval n) * squareCharacter q (P.eval n)) ≤ K := by
    obtain ⟨hp, hpl, hpu, hpd⟩ := hsP p hp
    obtain ⟨hq, hql, hqu, hqd⟩ := hsP q hq
    exact hoff p q hp hq hne hpl hpu hql hqu hpd hqd
  have hR : 1 < Real.sqrt L := by
    simpa using (Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hL1)
  have hF : 0 < Real.log 2 * Real.sqrt L / (2 * Real.log (Real.sqrt L)) := by
    positivity [Real.log_pos (show (1 : ℝ) < 2 by norm_num), Real.log_pos hR]
  refine (square_value_count_of_correlations P I S s K hSI hs hK hP' hvalues hcorr).trans ?_
  gcongr

end E365M1
