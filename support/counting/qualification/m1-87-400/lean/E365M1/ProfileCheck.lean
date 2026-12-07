import Mathlib.Data.Int.Basic

/-! Exact exponent arithmetic for M1.05. Coordinates are scaled by 2000 and
weights by 64,000,000. The analytic determinant estimates are separate. -/

namespace E365M1

inductive Payment where
  | proper | height | supplement
  deriving DecidableEq

structure ProfileKey where
  payment : Payment
  r : ℕ
  q : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq

structure Rectangle where
  key : ProfileKey
  a : ℕ
  c : ℕ
  threshold : ℕ

def shapeCutoff (r q : ℕ) : ℕ :=
  if r = 3 then (if q = 2 then 8 else 10)
  else if r = 4 then (if q = 2 then 10 else 12)
  else (if q = 2 then 11 else 13)

def meshDen : ℕ := 64000000

def meshNum (p : ℕ) : ℕ :=
  9 * p * (4000 - 3 * p)

def rowCountBelow (base step threshold : ℕ) : ℕ :=
  if base < threshold then (threshold - 1 - base) / step + 1 else 0

/-- Number and sum of terms strictly below a threshold in one arithmetic progression. -/
def weightPrefix (d low omega threshold : ℕ) : ℕ × ℕ :=
  (List.range d).foldl (fun (count, total) i =>
    let base := i * low
    let k := rowCountBelow base omega threshold
    (count + k, total + k * base + omega * (k * (k - 1) / 2))) (0, 0)

def rectangleCheck (row : Rectangle) : Bool := Id.run do
  let ⟨payment, r, q, lo, hi⟩ := row.key
  let a := row.a
  let c := row.c
  let proper := decide (a < r ∨ c < q)
  if a > 120 || c > 120 || !(proper == !(payment == Payment.height)) then
    return false
  let shifts := if proper then 0 else (a + 1 - r) * (c + 1 - q)
  let h := (a + 1) * (c + 1) - shifts
  let pairs := h * (h - 1) / 2
  let low := min (meshNum lo) (meshNum hi)
  let high := if 3 * lo ≤ 2000 && 2000 ≤ 3 * hi then 12000000 else
    max (meshNum lo) (meshNum hi)
  let omega := min meshDen (6 * low)
  let d := shapeCutoff r q
  let (count, sum) := weightPrefix d low omega row.threshold
  let (countThrough, _) := weightPrefix d low omega (row.threshold + 1)
  if pairs = 0 || omega = 0 || h ≤ count || countThrough < h then return false
  let weight := sum + (h - count) * row.threshold
  let clear (p : ℕ) := 8000 * (2 * a * p + c * (4000 - 3 * p))
  let net : ℤ := (h * max (clear lo) (clear hi) : ℕ) - (weight : ℤ)
  let gap : ℤ := 13920000 - (high : ℤ)  -- (87/400 - m_high) times meshDen.
  if proper then
    return decide (0 < gap ∧ net < gap * (pairs : ℤ))
  -- The height numerator uses denominator 5 * meshDen * shifts.
  let heightNum := 5 * net - (5 * gap - 32) * (pairs : ℤ)
  let sieveNum := (160000 * (hi : ℤ) - 10 * (low : ℤ) - 20 * gap) *
    (shifts : ℤ) + max 0 heightNum
  return decide (0 < gap ∧ 11947520 < low ∧
    heightNum < 45088000 * (shifts : ℤ) ∧ sieveNum < 0)

def expectedProfiles : List ProfileKey :=
  [(3, 2), (3, 3), (4, 2), (4, 3), (5, 2), (5, 3)].flatMap fun (r, q) =>
    let finish := if r = 3 then 926 else 784
    let regular := (List.range (finish - 510)).map fun j =>
      let lo := 510 + j
      let payment := if r = 3 ∧ q = 2 ∧ 627 ≤ lo ∧ lo < 710 then
        Payment.height else Payment.proper
      ⟨payment, r, q, lo, lo + 1⟩
    regular ++ (if r = 3 then [] else [⟨.supplement, r, q, 784, 788⟩])

end E365M1
