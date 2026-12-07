import E365M1.RootCheck

/-! The coarse capacity and prefix-cost tests from M1.07. The common scale
is 100,000 times lcm(1,...,12), so every division in the finite test is exact. -/

namespace E365M1

def rootLcm : ℕ := 27720

def rootScale : ℕ := 100000 * rootLcm

def heightScaled (a b : ℕ) : ℕ := 14090 * (rootLcm / b) * a

def scaledPairCap (size : ℕ) (parts : List ℕ) (e f : ℕ) : ℕ :=
  let d := parts.count e
  let g := parts.count f
  if e = f then
    max (heightScaled (d - 1) e)
      (max (heightScaled (chooseTwo d) size)
        (heightScaled ((d / 2) * ((d + 1) / 2)) size))
  else
    max (heightScaled g e) (max (heightScaled d f) (heightScaled (d * g) size))

structure CoarseState where
  cap : ℕ
  remaining : ℕ
  cost : ℕ
  prior : ℕ
  seen : List ℕ

def coarseStep (size : ℕ) (parts : List ℕ) (s : CoarseState) (e : ℕ) : CoarseState :=
  let d := parts.count e
  let catalogue := max (heightScaled (d + 1) e) (heightScaled (chooseTwo (d + 1)) size)
  let cap := if catalogue < 16629 * rootLcm then min s.cap (catalogue + 2039 * rootLcm)
    else s.cap
  let cap := s.seen.foldl (fun cap f => min cap (scaledPairCap size parts e f)) cap
  let added := min s.remaining (e * cap)
  ⟨cap, s.remaining - added, s.cost + s.prior * added, s.prior + e, e :: s.seen⟩

def coarseExcludes (top bottom : ℕ) (parts : List ℕ) : Bool :=
  let size := top - 6
  let degree := top - bottom
  let s := parts.foldl (coarseStep size parts) ⟨20435 * rootLcm, rootScale, 0, 0, []⟩
  let pairs := ((List.range parts.length).map fun i => parts[i]! * (parts.take i).sum).sum
  let budget := max (heightScaled (degree - parts.foldl min degree) 1) (heightScaled pairs size)
  decide (0 < s.remaining ∨ budget < s.cost)

def rootCompositions : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (rootCompositions n).flatMap fun
      | [] => [[1]]
      | k :: ks => [1 :: k :: ks, (k + 1) :: ks]

def supportedRootCompositions : List (ℕ × ℕ × List ℕ) :=
  ([9, 10, 12] : List ℕ).flatMap fun top =>
    ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ).flatMap fun bottom =>
      if bottom < top then
        (rootCompositions (top - bottom)).map (fun parts => (top, bottom, parts))
      else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem root_coarse_inventory :
    supportedRootCompositions.length = 4220 ∧
    (supportedRootCompositions.filter (fun (top, bottom, parts) =>
      coarseExcludes top bottom parts)).length = 4147 := by
  decide

end E365M1
