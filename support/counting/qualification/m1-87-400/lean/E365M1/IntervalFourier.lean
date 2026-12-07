import E365M1.QuarticCharacterInput
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The exact finite identities used before taking absolute values in the
short-interval square sieve. All transforms use counting measure. -/
namespace E365M1
open scoped BigOperators

noncomputable section

/-- Expand the periodic sum over the actual integers, including repeated
residues when the interval is longer than the modulus. -/
theorem integer_sum_fourier_completion (N : ℕ) [NeZero N]
    (I : Finset ℤ) (f : ZMod N → ℂ) :
    (∑ n ∈ I, f (n : ZMod N)) = (N : ℂ)⁻¹ *
      ∑ k : ZMod N, (∑ n ∈ I, ZMod.stdAddChar (k * (n : ZMod N))) * ZMod.dft f k := by
  have hinv (t : ZMod N) : f t = (N : ℂ)⁻¹ *
      ∑ k : ZMod N, ZMod.stdAddChar (k*t) * ZMod.dft f k := by
    have h := ZMod.invDFT_apply (ZMod.dft f) t
    rw [LinearEquiv.symm_apply_apply] at h
    simpa only [smul_eq_mul] using h
  calc
    (∑ n ∈ I, f (n : ZMod N)) =
        ∑ n ∈ I, (N : ℂ)⁻¹ * ∑ k : ZMod N, ZMod.stdAddChar (k*(n : ZMod N)) * ZMod.dft f k :=
      Finset.sum_congr rfl (fun n _ => hinv n)
    _ = (N : ℂ)⁻¹ * ∑ n ∈ I, ∑ k : ZMod N, ZMod.stdAddChar (k*(n : ZMod N)) * ZMod.dft f k :=
      (Finset.mul_sum ..).symm
    _ = (N : ℂ)⁻¹ * ∑ k : ZMod N, (∑ n ∈ I, ZMod.stdAddChar (k*(n : ZMod N))) * ZMod.dft f k := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]

/-- Factor a complete sum of multiplicatively separated CRT coordinates. -/
theorem crt_complete_sum_product (p q : ℕ) [NeZero p] [NeZero q] [NeZero (p*q)]
    (h : p.Coprime q) (f : ZMod p → ℂ) (g : ZMod q → ℂ) :
    (∑ z : ZMod (p*q), f ((ZMod.chineseRemainder h z).1) * g ((ZMod.chineseRemainder h z).2)) =
      (∑ a : ZMod p, f a) * (∑ b : ZMod q, g b) := by
  calc
    _ = ∑ w : ZMod p × ZMod q, f w.1 * g w.2 :=
      (ZMod.chineseRemainder h).toEquiv.sum_comp (fun w => f w.1 * g w.2)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm

end
end E365M1
