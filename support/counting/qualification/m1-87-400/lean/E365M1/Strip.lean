import E365M1.Targets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Uniform real arithmetic on the four added M1.05 intervals. The selected
rectangle's mesh clearing and weight coefficients are those of the packet. -/

namespace E365M1

noncomputable def mesh (ψ : ℝ) : ℝ := (9 / 8) * ψ * (1 - 3 * ψ / 2)

theorem supplement_exponent (ψ : ℝ) (hlo : 49 / 125 ≤ ψ) (hhi : ψ ≤ 197 / 500) :
    mesh ψ + max 0 ((9 * (2 - ψ) / 2 - (22 * mesh ψ + 2)) / 36) ≤
        15577097 / 72000000 ∧
    (15577097 / 72000000 : ℝ) < exponent := by
  have hlow : mesh (197 / 500) ≤ mesh ψ := by
    have hm := mul_nonneg (sub_nonneg.mpr hhi)
      (show 0 ≤ ψ + 197 / 500 - 2 / 3 by linarith)
    dsimp [mesh]
    nlinarith
  have hhigh : mesh ψ ≤ mesh (49 / 125) := by
    have hm := mul_nonneg (sub_nonneg.mpr hlo)
      (show 0 ≤ ψ + 49 / 125 - 2 / 3 by linarith)
    dsimp [mesh]
    nlinarith
  constructor
  · by_cases hsign : 0 ≤ (9 * (2 - ψ) / 2 - (22 * mesh ψ + 2)) / 36
    · rw [max_eq_right hsign]
      norm_num [mesh] at hlow hhigh ⊢
      nlinarith only [hlo, hlow, hhigh]
    · rw [max_eq_left (le_of_not_ge hsign), add_zero]
      exact hhigh.trans (by norm_num [mesh])
  · norm_num [exponent]

end E365M1
