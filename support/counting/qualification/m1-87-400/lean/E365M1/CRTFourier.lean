import E365M1.IntervalFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Keeping the CRT frequency twists explicit lets the square-root bound at
every prime frequency feed Fourier completion at the product modulus. -/
namespace E365M1
open scoped BigOperators

private theorem std_char_of_mul_cast (N p q : ℕ) [NeZero N] [NeZero p] [NeZero q]
    (hN : N = p*q) (i : ℤ) :
    ZMod.stdAddChar (((q : ℤ)*i : ℤ) : ZMod N) = ZMod.stdAddChar (i : ZMod p) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  push_cast
  rw [hN, Nat.cast_mul]
  field_simp [hp, hq] <;> ring

private theorem std_char_crt (p q : ℕ) [NeZero p] [NeZero q] [NeZero (p*q)]
    (h : p.Coprime q) (z : ZMod (p*q)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar ((ZMod.chineseRemainder h z).1 * (q : ZMod p)⁻¹) *
      ZMod.stdAddChar ((ZMod.chineseRemainder h z).2 * (p : ZMod q)⁻¹) := by
  let e := ZMod.chineseRemainder h
  let a := (e z).1 * (q : ZMod p)⁻¹
  let b := (e z).2 * (p : ZMod q)⁻¹
  have hleft : (q : ZMod p) * a = (e z).1 := by
    calc
      _ = (e z).1 * ((q : ZMod p) * (q : ZMod p)⁻¹) := by dsimp [a]; ring
      _ = _ := by rw [ZMod.coe_mul_inv_eq_one q h.symm, mul_one]
  have hright : (p : ZMod q) * b = (e z).2 := by
    calc
      _ = (e z).2 * ((p : ZMod q) * (p : ZMod q)⁻¹) := by dsimp [b]; ring
      _ = _ := by rw [ZMod.coe_mul_inv_eq_one p h, mul_one]
  have hz : ((((q : ℤ)*a.val + (p : ℤ)*b.val : ℤ)) : ZMod (p*q)) = z := by
    apply e.injective
    rw [map_intCast]
    apply Prod.ext
    · change (((q : ℤ)*a.val + (p : ℤ)*b.val : ℤ) : ZMod p) = (e z).1
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_self, zero_mul, add_zero] using hleft
    · change (((q : ℤ)*a.val + (p : ℤ)*b.val : ℤ) : ZMod q) = (e z).2
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_self, zero_mul, zero_add] using hright
  change ZMod.stdAddChar z = ZMod.stdAddChar a * ZMod.stdAddChar b
  conv_lhs => rw [← hz]
  rw [Int.cast_add, AddChar.map_add_eq_mul,
    std_char_of_mul_cast (p*q) p q rfl, std_char_of_mul_cast (p*q) q p (Nat.mul_comm p q)]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

set_option maxHeartbeats 2000000 in
/-- Exact DFT factorization at the two inverse-CRT-twisted frequencies. -/
theorem crt_product_dft (p q : ℕ) [NeZero p] [NeZero q] [NeZero (p*q)]
    (h : p.Coprime q) (f : ZMod p → ℂ) (g : ZMod q → ℂ) (k : ZMod (p*q)) :
    ZMod.dft (fun z : ZMod (p*q) =>
      f ((ZMod.chineseRemainder h z).1) * g ((ZMod.chineseRemainder h z).2)) k =
    ZMod.dft f ((ZMod.chineseRemainder h k).1 * (q : ZMod p)⁻¹) *
      ZMod.dft g ((ZMod.chineseRemainder h k).2 * (p : ZMod q)⁻¹) := by
  let e := ZMod.chineseRemainder h
  let a := (e k).1 * (q : ZMod p)⁻¹
  let b := (e k).2 * (p : ZMod q)⁻¹
  change ZMod.dft (fun z => f (e z).1 * g (e z).2) k = ZMod.dft f a * ZMod.dft g b
  simp only [ZMod.dft_apply, smul_eq_mul]
  calc
    _ = ∑ z : ZMod (p*q), (ZMod.stdAddChar (-((e z).1*a)) * f (e z).1) *
        (ZMod.stdAddChar (-((e z).2*b)) * g (e z).2) := by
      apply Finset.sum_congr rfl
      intro z _
      have hs : ZMod.stdAddChar (-(z*k)) =
          ZMod.stdAddChar (-((e z).1*a)) * ZMod.stdAddChar (-((e z).2*b)) := by
        simpa only [e, a, b, map_neg, map_mul, Prod.fst_neg, Prod.snd_neg,
          Prod.fst_mul, Prod.snd_mul, neg_mul, mul_assoc] using std_char_crt p q h (-(z*k))
      rw [hs]
      ring
    _ = _ := crt_complete_sum_product p q h
      (fun x => ZMod.stdAddChar (-(x*a)) * f x)
      (fun y => ZMod.stdAddChar (-(y*b)) * g y)

/-- The interval-sum norm after completion, with a uniform bound at every
frequency and with the exact finite Fourier weight of the integer set. -/
theorem integer_sum_le_fourier_weight (N : ℕ) [NeZero N]
    (I : Finset ℤ) (f : ZMod N → ℂ) (U : ℝ)
    (h : ∀ k : ZMod N, ‖ZMod.dft f k‖ ≤ U) :
    ‖∑ n ∈ I, f (n : ZMod N)‖ ≤ U / (N : ℝ) *
      ∑ k : ZMod N, ‖∑ n ∈ I, ZMod.stdAddChar (k * (n : ZMod N))‖ := by
  rw [integer_sum_fourier_completion N I f, norm_mul, norm_inv, Complex.norm_natCast]
  let V := fun k : ZMod N => ∑ n ∈ I, ZMod.stdAddChar (k * (n : ZMod N))
  have hsum : ‖∑ k : ZMod N, V k * ZMod.dft f k‖ ≤ ∑ k : ZMod N, ‖V k‖ * U := by
    apply norm_sum_le_of_le
    intro k _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h k) (norm_nonneg _)
  change (N : ℝ)⁻¹ * ‖∑ k : ZMod N, V k * ZMod.dft f k‖ ≤
    U / (N : ℝ) * ∑ k : ZMod N, ‖V k‖
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ k : ZMod N, ‖V k‖ * U :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by rw [← Finset.sum_mul]; ring

end E365M1
