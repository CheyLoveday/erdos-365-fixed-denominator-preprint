import E365M1.RootCoarse
import Mathlib.Data.List.Sort

/-! Root partitions are rebuilt without the archived certificate order.
Every root label is its block's smallest slot. -/
namespace E365M1

/-- Every ordered composition with positive parts is included in the coarse search. -/
theorem positive_composition_mem (n : ℕ) (parts : List ℕ)
    (hpos : ∀ i ∈ parts, 0 < i) (hsum : parts.sum = n) : parts ∈ rootCompositions n := by
  induction n using Nat.strong_induction_on generalizing parts with
  | h n ih =>
    cases parts with
    | nil =>
      have hz : 0 = n := by simpa only [List.sum_nil] using hsum
      subst n
      decide
    | cons m tail =>
      have hm : 0 < m := hpos m (by simp)
      have ht : ∀ i ∈ tail, 0 < i := fun i hi => hpos i (by simp [hi])
      have htotal : m + tail.sum = n := by simpa only [List.sum_cons] using hsum
      cases n with
      | zero => omega
      | succ n =>
        rw [rootCompositions, List.mem_flatMap]
        by_cases h₁ : m = 1
        · subst m
          refine ⟨tail, ih n (Nat.lt_succ_self n) tail ht (by omega), ?_⟩
          cases tail <;> simp
        · cases m with
          | zero => omega
          | succ k =>
            have hk : 0 < k := by omega
            refine ⟨k :: tail, ih n (Nat.lt_succ_self n) (k :: tail) ?_ ?_, by simp⟩
            · intro i hi
              rcases List.mem_cons.1 hi with rfl | hi
              · exact hk
              · exact ht i hi
            · simp only [List.sum_cons]
              omega

/-- Insert a smaller slot into a singleton or one existing block of the
same multiplicity. Each block is increasing in all enumerated partitions. -/
def insertRootSlot (parts : List ℕ) (slot : ℕ) (blocks : List (List ℕ)) : List (List (List ℕ)) :=
  ([slot] :: blocks) :: (List.range blocks.length).filterMap fun k =>
    if parts[slot]! == parts[blocks[k]!.head!]! then
      some (blocks.modify k (List.cons slot))
    else none

/-- Enumerate partitions by descending slot, independently of the supplied duals. -/
def rootPartitions (parts : List ℕ) : List (List (List ℕ)) :=
  (List.range parts.length).foldr (fun slot tail => tail.flatMap (insertRootSlot parts slot)) [[]]

abbrev RootPartitionKey := ℕ × ℕ × List ℕ × List ℕ

/-- The owner list is invariant under permutation of disjoint blocks. -/
def rootPartitionKey (top bottom : ℕ) (parts : List ℕ) (blocks : List (List ℕ)) : RootPartitionKey :=
  (top, bottom, parts, (List.range parts.length).map fun i =>
    ((blocks.find? fun block => block.contains i).getD []).head!)

def expectedRefinedRootKeys : List RootPartitionKey :=
  supportedRootCompositions.flatMap fun (top, bottom, parts) =>
    if coarseExcludes top bottom parts then [] else
      (rootPartitions parts).map (rootPartitionKey top bottom parts)

def pureCubeKeys : List RootPartitionKey :=
  [rootPartitionKey 9 0 [3,3,3] [[0,1,2]], rootPartitionKey 12 0 [3,3,3,3] [[0,1,2,3]]]

private def rootKeyDigits (key : RootPartitionKey) : List ℕ :=
  key.1 :: key.2.1 :: key.2.2.1 ++ 0 :: key.2.2.2

private def lexLE : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then lexLE as bs else decide (a < b)

def sortRootKeys (keys : List RootPartitionKey) : List RootPartitionKey :=
  keys.mergeSort fun a b => lexLE (rootKeyDigits a) (rootKeyDigits b)

/-- A finite control for mixed multiplicities. Slots `0` and `2` may share a
factor, while slot `1` is separate. -/
theorem root_partitions_mixed_control : (rootPartitions [3,2,3]).length = 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem refined_root_inventory : expectedRefinedRootKeys.length = 5165 := by decide

end E365M1
