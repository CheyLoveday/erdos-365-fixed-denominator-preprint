import E365M1.RootCoverage
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm

/-! The independently enumerated census and the archived table, augmented
by the two pure cubes, agree as multisets. Each key occurs exactly once. -/
namespace E365M1

/-- A collision in this finite fingerprint can only make the check fail.
Distinct fingerprints imply distinct keys by mapping a list. -/
private def fingerprint (k : RootPartitionKey) : ℕ :=
  (k.1 :: k.2.1 :: (k.2.2.1 ++ 0 :: k.2.2.2)).foldl (fun acc digit => 16*acc + digit) 1

private def codes := expectedRefinedRootKeys.map fingerprint
/-- A binary partition successfully separates a finite list when each leaf
contains at most one member. A smaller depth can only reject extra cases. -/
private def separated : ℕ → List ℕ → Bool
  | _, [] => true
  | _, [_] => true
  | 0, _ :: _ :: _ => false
  | n+1, a :: b :: rest =>
      let l := a :: b :: rest
      let p := fun k : ℕ => k.testBit (127-n)
      separated n (l.filter p) && separated n (l.filter fun k => !p k)

private theorem separated_nodup (n : ℕ) (l : List ℕ) : separated n l = true → l.Nodup := by
  induction n generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b,l⟩⟩ <;> simp [separated]
  | succ n ih =>
    rcases l with _ | ⟨a, _ | ⟨b,rest⟩⟩
    · simp
    · simp
    · let l := a :: b :: rest
      let p := fun k : ℕ => k.testBit (127-n)
      intro h
      change (separated n (l.filter p) && separated n (l.filter fun k => !p k)) = true at h
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      apply (List.filter_append_perm p l).nodup
      refine List.nodup_append.mpr ⟨ih _ h₁, ih _ h₂, ?_⟩
      intro u hu v hv he
      subst v
      have hpu := (List.mem_filter.mp hu).2
      have hnu := (List.mem_filter.mp hv).2
      simp [hpu] at hnu

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem census_separates : separated 128 codes = true := by decide

theorem refined_root_keys_nodup : expectedRefinedRootKeys.Nodup := by
  exact List.Nodup.of_map fingerprint (separated_nodup 128 codes census_separates)

/-- Membership in the checked census, distinctness and equal lengths give
an exact permutation, including the two cases proved by other arguments. -/
theorem checked_root_key_bijection :
    expectedRefinedRootKeys.Perm (checkedRootCases.map checkedRootKey ++ pureCubeKeys) := by
  apply (List.subperm_of_subset refined_root_keys_nodup ?_).perm_of_length_le
  · rw [List.length_append, List.length_map, checkedRootCases_count, refined_root_inventory]
    decide
  · intro k hk
    rcases expected_refined_key_covered hk with hp | ⟨c,hc,he,_⟩
    · exact List.mem_append_right _ hp
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,he⟩)

theorem checked_root_table_nodup :
    (checkedRootCases.map checkedRootKey ++ pureCubeKeys).Nodup := by
  exact checked_root_key_bijection.nodup refined_root_keys_nodup

end E365M1
