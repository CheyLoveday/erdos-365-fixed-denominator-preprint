import E365M1.SquareSieve
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Prime supply for M1.06. A fixed-ratio interval of primes of order
`√L` suffices. The elementary Chebyshev bounds give ratio 16. -/

namespace E365M1
open Filter
open scoped BigOperators
noncomputable section

def sievePrimes (R : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊16 * R⌋₊) \ (Nat.primesLE ⌊R⌋₊)

theorem mem_sievePrimes {R : ℝ} (hR : 0 ≤ R) (p : ℕ) :
    p ∈ sievePrimes R ↔ p.Prime ∧ R < (p : ℝ) ∧ (p : ℝ) ≤ 16 * R := by
  rw [sievePrimes, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  rw [Nat.le_floor_iff (by positivity : 0 ≤ 16 * R), Nat.le_floor_iff hR]
  rw [← not_le]
  tauto

/-- An order-`R` panel with size bounded below by `(log 2) R / log R`.
In the sieve set `R = √L`. This uses no prime number theorem premise. -/
theorem sievePrimes_large :
    ∃ R₀ : ℝ, 16 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      Real.log 2 * R / Real.log R ≤ ((sievePrimes R).card : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨A, hA⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le hlog2)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (Real.isLittleO_log_id_atTop.bound (show 0 < Real.log 2 / 4 by positivity))
  refine ⟨max 16 (max A B), le_max_left _ _, ?_⟩
  intro R hR
  have hR16 : 16 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have h16R : 1 < 16 * R := by linarith
  have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
  have hlog16R : 0 < Real.log (16 * R) := Real.log_pos h16R
  have hupper := hA R ((le_max_left _ _).trans ((le_max_right _ _).trans hR))
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlogUpper : Real.log (16 * R) ≤ 2 * Real.log R := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hR16
    rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) hR0.ne']
    linarith
  have hB' : B ≤ 16 * R + 2 := by
    have := (le_max_right A B).trans ((le_max_right 16 (max A B)).trans hR)
    linarith
  have herror := hB (16 * R + 2) hB'
  change ‖Real.log (16 * R + 2)‖ ≤ (Real.log 2 / 4) * ‖(16 * R + 2 : ℝ)‖ at herror
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
    abs_of_pos (by linarith : (0 : ℝ) < 16 * R + 2)] at herror
  have hnum : 8 * (Real.log 2 * R) ≤ (16 * R - 1) * Real.log 2 - Real.log (16 * R + 2) := by
    nlinarith [mul_nonneg hlog2.le (show 0 ≤ R - 16 by linarith)]
  have hlower : 4 * (Real.log 2 * R / Real.log R) ≤ (Nat.primeCounting ⌊16 * R⌋₊ : ℝ) := by
    calc
      _ = (8 * (Real.log 2 * R)) / (2 * Real.log R) := by ring
      _ ≤ (8 * (Real.log 2 * R)) / Real.log (16 * R) :=
        div_le_div_of_nonneg_left (by positivity) hlog16R hlogUpper
      _ ≤ ((16 * R - 1) * Real.log 2 - Real.log (16 * R + 2)) / Real.log (16 * R) :=
        div_le_div_of_nonneg_right hnum hlog16R.le
      _ ≤ _ := Chebyshev.pi_ge' h16R
  have hupper' : (Nat.primeCounting ⌊R⌋₊ : ℝ) ≤ 3 * (Real.log 2 * R / Real.log R) := by
    convert hupper using 1
    rw [hlog4]
    ring
  have hsub : Nat.primesLE ⌊R⌋₊ ⊆ Nat.primesLE ⌊16 * R⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (by linarith))
  have hcard : (sievePrimes R).card + (Nat.primesLE ⌊R⌋₊).card =
      (Nat.primesLE ⌊16 * R⌋₊).card := by
    rw [sievePrimes, Finset.card_sdiff_of_subset hsub]
    exact Nat.sub_add_cancel (Finset.card_le_card hsub)
  have hcount : ((sievePrimes R).card : ℝ) + (Nat.primeCounting ⌊R⌋₊ : ℝ) =
      (Nat.primeCounting ⌊16 * R⌋₊ : ℝ) := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast hcard
  linarith

/-- Removing primes that divide a nonzero integer of polynomial height
costs at most its logarithmic height divided by `log 2`. -/
theorem prime_divisor_panel_bound (s : Finset ℕ) (N : ℕ) (hN : 0 < N)
    (hp : ∀ p ∈ s, p.Prime) (hd : ∀ p ∈ s, p ∣ N) :
    (s.card : ℝ) * Real.log 2 ≤ Real.log N := by
  have hprod : (∏ p ∈ s, p) ∣ N := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hps q hqs hpq
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p hps) (hp q hqs)).mpr hpq)
    · exact hd
  have htwo : 2 ^ s.card ≤ ∏ p ∈ s, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun p hps => (hp p hps).two_le)
  have hn : ((2 : ℝ) ^ s.card) ≤ (N : ℝ) := by
    exact_mod_cast htwo.trans (Nat.le_of_dvd hN hprod)
  have hlog := Real.log_le_log (by positivity) hn
  rwa [Real.log_pow] at hlog

/-- The actual Legendre character, totalized off the prime indices. -/
noncomputable def squareCharacter (p : ℕ) (a : ℤ) : ℝ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    (legendreSym p a : ℝ)
  else 0

theorem squareCharacter_sq_le_one (p : ℕ) (a : ℤ) : squareCharacter p a ^ 2 ≤ 1 := by
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    rw [squareCharacter, dite_eq_left hp]
    by_cases h : (a : ZMod p) = 0
    · rw [(legendreSym.eq_zero_iff p a).mpr h]
      norm_num
    · exact_mod_cast (legendreSym.sq_one p h).le
  · norm_num [squareCharacter, hp]

/-- A nonzero integer square contributes one at each prime not dividing it,
and zero at each prime dividing it. -/
theorem squareCharacter_sum_on_square (s : Finset ℕ) (a : ℤ)
    (hp : ∀ p ∈ s, p.Prime) (ha : IsSquare a) :
    (∑ p ∈ s, squareCharacter p a) = ((s.filter (fun p => ¬ p ∣ a.natAbs)).card : ℝ) := by
  classical
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hps
  have hprime := hp p hps
  let : Fact p.Prime := ⟨hprime⟩
  rw [squareCharacter, dite_eq_left hprime]
  have hmod : (a : ZMod p) = 0 ↔ p ∣ a.natAbs := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
  by_cases hdiv : p ∣ a.natAbs
  · simp [(legendreSym.eq_zero_iff p a).mpr (hmod.mpr hdiv), hdiv]
  · have h := (legendreSym.eq_one_iff p (mt hmod.mp hdiv)).mpr
      (ha.map (Int.castRingHom (ZMod p)))
    simp [h, hdiv]

theorem squareCharacter_large_on_square (s : Finset ℕ) (a : ℤ) (ha0 : a ≠ 0)
    (hp : ∀ p ∈ s, p.Prime) (ha : IsSquare a)
    (hlarge : 2 * Real.log a.natAbs ≤ (s.card : ℝ) * Real.log 2) :
    (s.card : ℝ) / 2 ≤ ∑ p ∈ s, squareCharacter p a := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := s) (fun p : ℕ => p ∣ a.natAbs)
  have hsplit' : ((s.filter (fun p => p ∣ a.natAbs)).card : ℝ) +
      ((s.filter (fun p => ¬ p ∣ a.natAbs)).card : ℝ) = s.card := by
    exact_mod_cast hsplit
  have hbad := prime_divisor_panel_bound (s.filter (fun p => p ∣ a.natAbs)) a.natAbs
    (Int.natAbs_pos.mpr ha0) (fun p h => hp p (Finset.mem_filter.mp h).1)
    (fun p h => (Finset.mem_filter.mp h).2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [squareCharacter_sum_on_square s a hp ha]
  by_contra! h
  have ht := mul_lt_mul_of_pos_right h hlog
  have he := congrArg (fun x : ℝ => x * Real.log 2) hsplit'
  rw [add_mul] at he
  linarith

/-- The finite sieve on actual polynomial values now requires only the
panel size versus value height and the off-diagonal correlation bound. -/
theorem square_value_count_of_correlations (P : Polynomial ℤ) (I S : Finset ℤ)
    (s : Finset ℕ) (K : ℝ) (hSI : S ⊆ I) (hsc : 0 < s.card) (hK : 0 ≤ K)
    (hp : ∀ p ∈ s, p.Prime)
    (hS : ∀ n ∈ S, P.eval n ≠ 0 ∧ IsSquare (P.eval n) ∧
      2 * Real.log (P.eval n).natAbs ≤ (s.card : ℝ) * Real.log 2)
    (hoff : ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
      (∑ n ∈ I, squareCharacter p (P.eval n) * squareCharacter q (P.eval n)) ≤ K) :
    (S.card : ℝ) ≤ 4 * ((I.card : ℝ) / (s.card : ℝ) + K) := by
  refine squareSieveBound I S s (fun p n => squareCharacter p (P.eval n)) K
    hSI (by exact_mod_cast hsc) hK ?_ ?_ hoff
  · intro n hn
    obtain ⟨hne, hsquare, hsize⟩ := hS n hn
    exact squareCharacter_large_on_square s (P.eval n) hne hp hsquare hsize
  · intro p _
    calc
      _ ≤ ∑ _ ∈ I, (1 : ℝ) := Finset.sum_le_sum (fun n _ => squareCharacter_sq_le_one p _)
      _ = _ := by simp

end
end E365M1
