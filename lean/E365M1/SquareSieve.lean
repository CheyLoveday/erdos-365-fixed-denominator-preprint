import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The finite second-moment step in M1.06. The off-diagonal character sum
and existence of the prime panel are separate analytic inputs. -/

namespace E365M1

theorem squareSieveBound {α ι : Type} [DecidableEq ι]
    (I S : Finset α) (P : Finset ι) (χ : ι → α → ℝ) (K : ℝ)
    (hSI : S ⊆ I) (hP : 0 < (P.card : ℝ)) (hK : 0 ≤ K)
    (hhalf : ∀ n ∈ S, (P.card : ℝ) / 2 ≤ ∑ p ∈ P, χ p n)
    (hdiag : ∀ p ∈ P, (∑ n ∈ I, χ p n ^ 2) ≤ (I.card : ℝ))
    (hoff : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (∑ n ∈ I, χ p n * χ q n) ≤ K) :
    (S.card : ℝ) ≤ 4 * ((I.card : ℝ) / (P.card : ℝ) + K) := by
  let J : ℝ := P.card
  let L : ℝ := I.card
  let F (n : α) := ∑ p ∈ P, χ p n
  have hJ : 0 < J := hP
  have hcolumns : ∀ p ∈ P, (∑ q ∈ P, ∑ n ∈ I, χ p n * χ q n) ≤ L + J * K := by
    intro p hp
    have hpp : (∑ n ∈ I, χ p n * χ p n) ≤ L := by
      simpa [L, pow_two] using hdiag p hp
    have hrest : (∑ q ∈ P.erase p, ∑ n ∈ I, χ p n * χ q n) ≤ J * K := by
      calc
        _ ≤ ∑ _ ∈ P.erase p, K := Finset.sum_le_sum fun q hq =>
          hoff p hp q (Finset.mem_erase.mp hq).2 (Ne.symm (Finset.mem_erase.mp hq).1)
        _ = ((P.erase p).card : ℝ) * K := by simp
        _ ≤ J * K := mul_le_mul_of_nonneg_right
          (by
            change ((P.erase p).card : ℝ) ≤ (P.card : ℝ)
            exact_mod_cast Finset.card_le_card (Finset.erase_subset p P)) hK
    rw [← Finset.sum_erase_add _ _ hp]
    linarith
  have hexpand :
      (∑ n ∈ I, F n ^ 2) = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ I, χ p n * χ q n := by
    simp only [F, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := I) (t := P)]
    apply Finset.sum_congr rfl
    intro p _
    calc
      _ = ∑ q ∈ P, ∑ n ∈ I, χ q n * χ p n := Finset.sum_comm
      _ = _ := by simp only [mul_comm]
  have hupper : (∑ n ∈ I, F n ^ 2) ≤ J * (L + J * K) := by
    rw [hexpand]
    calc
      _ ≤ ∑ _ ∈ P, (L + J * K) := Finset.sum_le_sum hcolumns
      _ = _ := by simp [J, mul_add]
  have hmain : (S.card : ℝ) * (J / 2) ^ 2 ≤ J * (L + J * K) := by
    calc
      _ = ∑ _ ∈ S, (J / 2) ^ 2 := by simp
      _ ≤ ∑ n ∈ S, F n ^ 2 := Finset.sum_le_sum fun n hn =>
        pow_le_pow_left₀ (by positivity) (hhalf n hn) 2
      _ ≤ ∑ n ∈ I, F n ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hSI
        (fun n _ _ => sq_nonneg (F n))
      _ ≤ _ := hupper
  have heq : J * (L + J * K) = (4 * (L / J + K)) * (J / 2) ^ 2 := by
    field_simp
    ring
  rw [heq] at hmain
  exact le_of_mul_le_mul_right hmain (by positivity)

end E365M1
