import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! The threshold method for bounding the sum of distinct low weights in M1.04–05. -/

namespace E365M1

/-- The sum of any selected weights is at least the threshold times the number
selected, minus the total deficit below threshold in the allowed finite set. -/
theorem weight_threshold_lower {ι : Type} (U S : Finset ι) (w : ι → ℤ) (threshold : ℤ)
    (hSU : S ⊆ U) :
    (S.card : ℤ) * threshold - ∑ k ∈ U, max 0 (threshold - w k) ≤ ∑ k ∈ S, w k := by
  have hterm (k : ι) : threshold ≤ w k + max 0 (threshold - w k) := by
    have := le_max_right 0 (threshold - w k)
    omega
  have hsum : (S.card : ℤ) * threshold ≤
      (∑ k ∈ S, w k) + ∑ k ∈ S, max 0 (threshold - w k) := by
    rw [← Finset.sum_add_distrib]
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := S) (fun k _ => hterm k))
  have hdeficit := Finset.sum_le_sum_of_subset_of_nonneg hSU
    (fun k _ _ => le_max_left 0 (threshold - w k))
  omega

end E365M1
