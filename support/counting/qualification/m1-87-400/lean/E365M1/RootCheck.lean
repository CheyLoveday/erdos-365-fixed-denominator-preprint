import Mathlib.Data.Int.Basic

/-! Exact finite LP arithmetic from M1.07. Row right sides are multiplied by 100,000.
Coordinates are the common skew, factor heights, then ordered root proximities. -/

namespace E365M1

structure RootCase where
  top : ℕ
  bottom : ℕ
  parts : List ℕ
  blocks : List (List ℕ)
  denominator : ℕ
  weights : List (ℕ × ℕ)

/-- Sparse coefficients, with the right side scaled by 100,000. -/
abbrev RootRow := List (ℕ × ℤ) × ℤ

def chooseTwo (n : ℕ) : ℕ := n * (n - 1) / 2

def rootRows (c : RootCase) : List RootRow := Id.run do
  let parts := c.parts.toArray
  let blocks := c.blocks.toArray
  let indices := List.range parts.size
  let factors := List.range blocks.size
  let degree := c.top - c.bottom
  let mult (g : ℕ) := parts[blocks[g]!.head!]!
  let size (g : ℕ) := blocks[g]!.length
  let nVar := 1 + blocks.size
  let t (i : ℕ) := nVar + i
  let gvar (g : ℕ) := g + 1
  let hc : List (ℕ × ℤ) := (0, ((c.top - 6 : ℕ) : ℤ)) :: factors.map (fun g => (gvar g, (mult g : ℤ)))
  let limits : List RootRow := indices.flatMap fun i =>
    [( [(t i, 1)], 20435)] ++
      if i = 0 then [] else [([(t i, 1), (t (i - 1), -1)], 0)]
  let prefixes := indices.map fun i => (c.parts.take i).sum
  let products := (indices.zip prefixes).map fun (i, prior) => parts[i]! * prior
  let aggregate : RootRow :=
    (((0, -(products.sum : ℤ)) :: factors.map (fun g =>
       (gvar g, -((mult g * (degree - mult g) : ℕ) : ℤ)))) ++
       (indices.zip products).map (fun (i, w) => (t i, (w : ℤ))), 0)
  let owner (i : ℕ) := c.blocks.findIdx (fun block => block.contains i)
  let pairs : List RootRow := indices.flatMap fun i => (List.range i).map fun j =>
    let g := owner i
    let g' := owner j
    let d := size g
    let d' := size g'
    if g = g' then
      ([(t i, 1), (0, -(chooseTwo d : ℤ)), (gvar g, -((d - 1 : ℕ) : ℤ))], 0)
    else
      ([(t i, 1), (0, -((d * d' : ℕ) : ℤ)), (gvar g, -(d' : ℤ)), (gvar g', -(d : ℤ))], 0)
  let catalogue : List RootRow := factors.flatMap fun g =>
    let d := size g
    blocks[g]!.map fun i =>
      ([(t i, 1), (0, -(chooseTwo (d + 1) : ℤ)), (gvar g, -((d + 1 : ℕ) : ℤ))], 3806)
  return [(hc, 14090)] ++ limits ++ [aggregate] ++ pairs ++ catalogue

def rootShapeOK (c : RootCase) : Bool := Id.run do
  if !(c.top == 9 || c.top == 10 || c.top == 12) || c.bottom ≥ c.top then return false
  if !([0, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ).contains c.bottom then return false
  if c.parts.sum != c.top - c.bottom || c.parts.contains 0 then return false
  let slots := c.blocks.flatten
  if slots.length != c.parts.length ||
      !(List.range c.parts.length).all (fun i => slots.count i == 1) then return false
  return c.blocks.all fun block =>
    !block.isEmpty && block.all (fun i => c.parts[i]! == c.parts[block.head!]!)

def rootDualCheck (c : RootCase) : Bool := Id.run do
  if !rootShapeOK c || c.denominator = 0 then return false
  let rows := (rootRows c).toArray
  if !c.weights.all (fun (i, _) => i < rows.size) then return false
  let rowIds := c.weights.map Prod.fst
  if !rowIds.all (fun i => rowIds.count i == 1) then return false
  let weighted := c.weights.map fun (i, y) => (rows[i]!, y)
  let right := (weighted.map fun (row, y) => (y : ℤ) * row.2).sum
  -- (1 - 4003/160000) * 100000 = 779985/8.
  if 779985 * (c.denominator : ℤ) < 8 * right then return false
  let objective := (List.replicate (1 + c.blocks.length) 0 ++ c.parts).toArray
  return (List.range objective.size).all fun j =>
    let left := (weighted.map fun (row, y) => (y : ℤ) *
      (row.1.filterMap (fun (k, v) => if j = k then some v else none)).sum).sum
    decide (((objective[j]! : ℕ) : ℤ) * (c.denominator : ℤ) ≤ left)

end E365M1
