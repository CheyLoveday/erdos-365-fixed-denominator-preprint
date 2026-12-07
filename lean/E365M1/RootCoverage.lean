import E365M1.RootPartitions
import E365M1.RootData

/-! Compare the independently rebuilt root keys with chunks of the actual
checked dual table. Chunk offsets select work for the kernel; the comparison
uses the key projected directly from each selected certificate. -/

namespace E365M1

abbrev RootShape := ℕ × ℕ × List ℕ

private def relevantShapes : List RootShape :=
  supportedRootCompositions.filter fun (top, bottom, parts) => !coarseExcludes top bottom parts

private def shapeTag (s : RootShape) : RootPartitionKey := (s.1, s.2.1, s.2.2, [])

private def keysForShape (s : RootShape) : List RootPartitionKey :=
  (rootPartitions s.2.2).map (rootPartitionKey s.1 s.2.1 s.2.2)

def checkedRootKey (c : RootCase) : RootPartitionKey := rootPartitionKey c.top c.bottom c.parts c.blocks

private structure RootCertificateRange where
  shape : RootShape
  segments : List (ℕ × ℕ × ℕ)

private def storedRootChunks : List (List RootCase) :=
  [rootChunk0, rootChunk1, rootChunk2, rootChunk3, rootChunk4, rootChunk5,
    rootChunk6, rootChunk7, rootChunk8, rootChunk9, rootChunk10, rootChunk11,
    rootChunk12, rootChunk13, rootChunk14, rootChunk15, rootChunk16, rootChunk17,
    rootChunk18, rootChunk19, rootChunk20, rootChunk21, rootChunk22, rootChunk23,
    rootChunk24, rootChunk25, rootChunk26, rootChunk27, rootChunk28, rootChunk29,
    rootChunk30, rootChunk31, rootChunk32, rootChunk33, rootChunk34, rootChunk35,
    rootChunk36, rootChunk37, rootChunk38, rootChunk39, rootChunk40, rootChunk41,
    rootChunk42, rootChunk43, rootChunk44, rootChunk45, rootChunk46, rootChunk47,
    rootChunk48, rootChunk49, rootChunk50, rootChunk51, rootChunk52, rootChunk53,
    rootChunk54, rootChunk55, rootChunk56, rootChunk57, rootChunk58, rootChunk59,
    rootChunk60, rootChunk61, rootChunk62, rootChunk63, rootChunk64, rootChunk65,
    rootChunk66, rootChunk67, rootChunk68, rootChunk69, rootChunk70, rootChunk71,
    rootChunk72, rootChunk73, rootChunk74, rootChunk75, rootChunk76, rootChunk77,
    rootChunk78, rootChunk79, rootChunk80, rootChunk81, rootChunk82, rootChunk83,
    rootChunk84, rootChunk85, rootChunk86, rootChunk87, rootChunk88, rootChunk89,
    rootChunk90, rootChunk91, rootChunk92, rootChunk93, rootChunk94, rootChunk95,
    rootChunk96, rootChunk97, rootChunk98, rootChunk99, rootChunk100, rootChunk101,
    rootChunk102, rootChunk103, rootChunk104, rootChunk105, rootChunk106, rootChunk107]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem flatten_stored_root_chunks : storedRootChunks.flatten = checkedRootCases := by
  simp only [storedRootChunks, checkedRootCases, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

private def selectedRootRows (r : RootCertificateRange) : List RootCase :=
  r.segments.flatMap fun (block, offset, count) =>
    (((storedRootChunks[block]?).getD []).drop offset).take count

private theorem selected_root_rows_mem {r : RootCertificateRange} {c : RootCase}
    (hc : c ∈ selectedRootRows r) : c ∈ checkedRootCases := by
  obtain ⟨⟨k, offset, count⟩, _, hc⟩ := List.mem_flatMap.mp hc
  have hrow : c ∈ (storedRootChunks[k]?).getD [] :=
    List.mem_of_mem_drop (List.mem_of_mem_take hc)
  cases hchunk : storedRootChunks[k]? with
  | none => simp [hchunk] at hrow
  | some rows =>
    rw [← flatten_stored_root_chunks]
    exact List.mem_flatten.mpr ⟨rows, List.mem_of_getElem? hchunk, by simpa [hchunk] using hrow⟩

private def selectedRootKeys (r : RootCertificateRange) : List RootPartitionKey :=
  (selectedRootRows r).map checkedRootKey ++
    pureCubeKeys.filter (fun k => (k.1, k.2.1, k.2.2.1) == r.shape)

private def rangeMatches (r : RootCertificateRange) : Bool :=
  (keysForShape r.shape).isPerm (selectedRootKeys r)

set_option maxHeartbeats 0
set_option maxRecDepth 40000

private def rangeBatch0 : List RootCertificateRange := [
  ⟨(9, 0, [3, 3, 3]), [(0, 0, 4)]⟩,
  ⟨(12, 0, [1, 1, 3, 1, 3, 3]), [(0, 4, 25)]⟩,
  ⟨(12, 0, [1, 1, 3, 3, 1, 3]), [(0, 29, 19), (1, 0, 6)]⟩,
  ⟨(12, 0, [1, 1, 3, 3, 3, 1]), [(1, 6, 25)]⟩,
  ⟨(12, 0, [1, 3, 1, 1, 3, 3]), [(1, 31, 17), (2, 0, 8)]⟩
]

private theorem rangeBatch0_matches : rangeBatch0.all rangeMatches = true := by decide

private def rangeBatch1 : List RootCertificateRange := [
  ⟨(12, 0, [1, 3, 1, 3, 1, 3]), [(2, 8, 25)]⟩,
  ⟨(12, 0, [1, 3, 1, 3, 3, 1]), [(2, 33, 15), (3, 0, 10)]⟩,
  ⟨(12, 0, [1, 3, 2, 3, 3]), [(3, 10, 5)]⟩,
  ⟨(12, 0, [1, 3, 3, 1, 1, 3]), [(3, 15, 25)]⟩,
  ⟨(12, 0, [1, 3, 3, 1, 3, 1]), [(3, 40, 8), (4, 0, 17)]⟩
]

private theorem rangeBatch1_matches : rangeBatch1.all rangeMatches = true := by decide

private def rangeBatch2 : List RootCertificateRange := [
  ⟨(12, 0, [1, 3, 3, 2, 3]), [(4, 17, 5)]⟩,
  ⟨(12, 0, [1, 3, 3, 3, 1, 1]), [(4, 22, 25)]⟩,
  ⟨(12, 0, [1, 3, 3, 3, 2]), [(4, 47, 1), (5, 0, 4)]⟩,
  ⟨(12, 0, [2, 2, 1, 1, 1, 1, 2, 2]), [(5, 4, 44), (6, 0, 48), (7, 0, 48), (8, 0, 48), (9, 0, 37)]⟩,
  ⟨(12, 0, [2, 2, 1, 1, 1, 2, 1, 2]), [(9, 37, 11), (10, 0, 48), (11, 0, 48), (12, 0, 48), (13, 0, 48), (14, 0, 22)]⟩
]

private theorem rangeBatch2_matches : rangeBatch2.all rangeMatches = true := by decide

private def rangeBatch3 : List RootCertificateRange := [
  ⟨(12, 0, [2, 2, 1, 1, 1, 2, 2, 1]), [(14, 22, 26), (15, 0, 48), (16, 0, 48), (17, 0, 48), (18, 0, 48), (19, 0, 7)]⟩,
  ⟨(12, 0, [2, 2, 1, 1, 2, 1, 1, 2]), [(19, 7, 41), (20, 0, 48), (21, 0, 48), (22, 0, 48), (23, 0, 40)]⟩,
  ⟨(12, 0, [2, 2, 1, 1, 2, 1, 2, 1]), [(23, 40, 8), (24, 0, 48), (25, 0, 48), (26, 0, 48), (27, 0, 48), (28, 0, 25)]⟩,
  ⟨(12, 0, [2, 2, 1, 1, 2, 2, 1, 1]), [(28, 25, 23), (29, 0, 48), (30, 0, 48), (31, 0, 48), (32, 0, 48), (33, 0, 10)]⟩,
  ⟨(12, 0, [2, 2, 1, 1, 2, 2, 2]), [(33, 10, 38), (34, 0, 48), (35, 0, 18)]⟩
]

private theorem rangeBatch3_matches : rangeBatch3.all rangeMatches = true := by decide

private def rangeBatch4 : List RootCertificateRange := [
  ⟨(12, 0, [2, 2, 1, 2, 1, 1, 1, 2]), [(35, 18, 30), (36, 0, 48), (37, 0, 48), (38, 0, 48), (39, 0, 48), (40, 0, 3)]⟩,
  ⟨(12, 0, [2, 2, 1, 2, 1, 1, 2, 1]), [(40, 3, 45), (41, 0, 48), (42, 0, 48), (43, 0, 48), (44, 0, 36)]⟩,
  ⟨(12, 0, [2, 2, 1, 2, 1, 2, 1, 1]), [(44, 36, 12), (45, 0, 48), (46, 0, 48), (47, 0, 48), (48, 0, 48), (49, 0, 21)]⟩,
  ⟨(12, 0, [2, 2, 1, 2, 1, 2, 2]), [(49, 21, 27), (50, 0, 48), (51, 0, 29)]⟩,
  ⟨(12, 0, [2, 2, 1, 2, 2, 1, 1, 1]), [(51, 29, 19), (52, 0, 48), (53, 0, 48), (54, 0, 48), (55, 0, 48), (56, 0, 14)]⟩
]

private theorem rangeBatch4_matches : rangeBatch4.all rangeMatches = true := by decide

private def rangeBatch5 : List RootCertificateRange := [
  ⟨(12, 0, [2, 2, 1, 2, 2, 1, 2]), [(56, 14, 34), (57, 0, 48), (58, 0, 22)]⟩,
  ⟨(12, 0, [2, 2, 1, 2, 2, 2, 1]), [(58, 22, 26), (59, 0, 48), (60, 0, 30)]⟩,
  ⟨(12, 0, [2, 2, 1, 2, 2, 3]), [(60, 30, 15)]⟩,
  ⟨(12, 0, [2, 2, 1, 2, 3, 2]), [(60, 45, 3), (61, 0, 12)]⟩,
  ⟨(12, 0, [2, 2, 1, 3, 2, 2]), [(61, 12, 15)]⟩
]

private theorem rangeBatch5_matches : rangeBatch5.all rangeMatches = true := by decide

private def rangeBatch6 : List RootCertificateRange := [
  ⟨(12, 0, [2, 2, 2, 1, 1, 1, 1, 2]), [(61, 27, 21), (62, 0, 48), (63, 0, 48), (64, 0, 48), (65, 0, 48), (66, 0, 12)]⟩,
  ⟨(12, 0, [2, 2, 2, 1, 1, 1, 2, 1]), [(66, 12, 36), (67, 0, 48), (68, 0, 48), (69, 0, 48), (70, 0, 45)]⟩,
  ⟨(12, 0, [2, 2, 2, 1, 1, 2, 1, 1]), [(70, 45, 3), (71, 0, 48), (72, 0, 48), (73, 0, 48), (74, 0, 48), (75, 0, 30)]⟩,
  ⟨(12, 0, [2, 2, 2, 1, 1, 2, 2]), [(75, 30, 18), (76, 0, 48), (77, 0, 38)]⟩,
  ⟨(12, 0, [2, 2, 2, 1, 2, 1, 1, 1]), [(77, 38, 10), (78, 0, 48), (79, 0, 48), (80, 0, 48), (81, 0, 48), (82, 0, 23)]⟩
]

private theorem rangeBatch6_matches : rangeBatch6.all rangeMatches = true := by decide

private def rangeBatch7 : List RootCertificateRange := [
  ⟨(12, 0, [2, 2, 2, 1, 2, 1, 2]), [(82, 23, 25), (83, 0, 48), (84, 0, 31)]⟩,
  ⟨(12, 0, [2, 2, 2, 1, 2, 2, 1]), [(84, 31, 17), (85, 0, 48), (86, 0, 39)]⟩,
  ⟨(12, 0, [2, 2, 2, 1, 2, 3]), [(86, 39, 9), (87, 0, 6)]⟩,
  ⟨(12, 0, [2, 2, 2, 1, 3, 2]), [(87, 6, 15)]⟩,
  ⟨(12, 0, [2, 2, 2, 2, 1, 1, 1, 1]), [(87, 21, 27), (88, 0, 48), (89, 0, 48), (90, 0, 48), (91, 0, 48), (92, 0, 6)]⟩
]

private theorem rangeBatch7_matches : rangeBatch7.all rangeMatches = true := by decide

private def rangeBatch8 : List RootCertificateRange := [
  ⟨(12, 0, [2, 2, 2, 2, 1, 1, 2]), [(92, 6, 42), (93, 0, 48), (94, 0, 14)]⟩,
  ⟨(12, 0, [2, 2, 2, 2, 1, 2, 1]), [(94, 14, 34), (95, 0, 48), (96, 0, 22)]⟩,
  ⟨(12, 0, [2, 2, 2, 2, 1, 3]), [(96, 22, 15)]⟩,
  ⟨(12, 0, [2, 2, 2, 2, 2, 1, 1]), [(96, 37, 11), (97, 0, 48), (98, 0, 45)]⟩,
  ⟨(12, 0, [2, 2, 2, 2, 3, 1]), [(98, 45, 3), (99, 0, 12)]⟩
]

private theorem rangeBatch8_matches : rangeBatch8.all rangeMatches = true := by decide

private def rangeBatch9 : List RootCertificateRange := [
  ⟨(12, 0, [2, 2, 2, 3, 1, 2]), [(99, 12, 15)]⟩,
  ⟨(12, 0, [2, 2, 2, 3, 2, 1]), [(99, 27, 15)]⟩,
  ⟨(12, 0, [2, 2, 3, 1, 2, 2]), [(99, 42, 6), (100, 0, 9)]⟩,
  ⟨(12, 0, [2, 2, 3, 2, 1, 2]), [(100, 9, 15)]⟩,
  ⟨(12, 0, [2, 2, 3, 2, 2, 1]), [(100, 24, 15)]⟩
]

private theorem rangeBatch9_matches : rangeBatch9.all rangeMatches = true := by decide

private def rangeBatch10 : List RootCertificateRange := [
  ⟨(12, 0, [3, 1, 1, 1, 3, 3]), [(100, 39, 9), (101, 0, 16)]⟩,
  ⟨(12, 0, [3, 1, 1, 3, 1, 3]), [(101, 16, 25)]⟩,
  ⟨(12, 0, [3, 1, 1, 3, 3, 1]), [(101, 41, 7), (102, 0, 18)]⟩,
  ⟨(12, 0, [3, 1, 2, 3, 3]), [(102, 18, 5)]⟩,
  ⟨(12, 0, [3, 1, 3, 1, 1, 3]), [(102, 23, 25)]⟩
]

private theorem rangeBatch10_matches : rangeBatch10.all rangeMatches = true := by decide

private def rangeBatch11 : List RootCertificateRange := [
  ⟨(12, 0, [3, 1, 3, 1, 3, 1]), [(103, 0, 25)]⟩,
  ⟨(12, 0, [3, 1, 3, 2, 3]), [(103, 25, 5)]⟩,
  ⟨(12, 0, [3, 1, 3, 3, 1, 1]), [(103, 30, 18), (104, 0, 7)]⟩,
  ⟨(12, 0, [3, 1, 3, 3, 2]), [(104, 7, 5)]⟩,
  ⟨(12, 0, [3, 2, 1, 3, 3]), [(104, 12, 5)]⟩
]

private theorem rangeBatch11_matches : rangeBatch11.all rangeMatches = true := by decide

private def rangeBatch12 : List RootCertificateRange := [
  ⟨(12, 0, [3, 2, 3, 1, 3]), [(104, 17, 5)]⟩,
  ⟨(12, 0, [3, 2, 3, 3, 1]), [(104, 22, 5)]⟩,
  ⟨(12, 0, [3, 3, 1, 1, 1, 3]), [(104, 27, 21), (105, 0, 4)]⟩,
  ⟨(12, 0, [3, 3, 1, 1, 3, 1]), [(105, 4, 25)]⟩,
  ⟨(12, 0, [3, 3, 1, 2, 3]), [(105, 29, 5)]⟩
]

private theorem rangeBatch12_matches : rangeBatch12.all rangeMatches = true := by decide

private def rangeBatch13 : List RootCertificateRange := [
  ⟨(12, 0, [3, 3, 1, 3, 1, 1]), [(105, 34, 14), (106, 0, 11)]⟩,
  ⟨(12, 0, [3, 3, 1, 3, 2]), [(106, 11, 5)]⟩,
  ⟨(12, 0, [3, 3, 2, 1, 3]), [(106, 16, 5)]⟩,
  ⟨(12, 0, [3, 3, 2, 3, 1]), [(106, 21, 5)]⟩,
  ⟨(12, 0, [3, 3, 3, 1, 1, 1]), [(106, 26, 22), (107, 0, 3)]⟩
]

private theorem rangeBatch13_matches : rangeBatch13.all rangeMatches = true := by decide

private def rangeBatch14 : List RootCertificateRange := [
  ⟨(12, 0, [3, 3, 3, 1, 2]), [(107, 3, 5)]⟩,
  ⟨(12, 0, [3, 3, 3, 2, 1]), [(107, 8, 5)]⟩,
  ⟨(12, 0, [3, 3, 3, 3]), [(107, 13, 14)]⟩
]

private theorem rangeBatch14_matches : rangeBatch14.all rangeMatches = true := by decide

private def rootCertificateRanges : List RootCertificateRange :=
  rangeBatch0 ++
  rangeBatch1 ++
  rangeBatch2 ++
  rangeBatch3 ++
  rangeBatch4 ++
  rangeBatch5 ++
  rangeBatch6 ++
  rangeBatch7 ++
  rangeBatch8 ++
  rangeBatch9 ++
  rangeBatch10 ++
  rangeBatch11 ++
  rangeBatch12 ++
  rangeBatch13 ++
  rangeBatch14
private theorem root_ranges_match : rootCertificateRanges.all rangeMatches = true := by
  simp only [rootCertificateRanges, List.all_append, rangeBatch0_matches,
    rangeBatch1_matches,
    rangeBatch2_matches,
    rangeBatch3_matches,
    rangeBatch4_matches,
    rangeBatch5_matches,
    rangeBatch6_matches,
    rangeBatch7_matches,
    rangeBatch8_matches,
    rangeBatch9_matches,
    rangeBatch10_matches,
    rangeBatch11_matches,
    rangeBatch12_matches,
    rangeBatch13_matches,
    rangeBatch14_matches, Bool.and_true]

private theorem root_shape_keys_match :
    (relevantShapes.map shapeTag).isPerm
      (rootCertificateRanges.map fun r => shapeTag r.shape) = true := by decide

/-- Replacing a missing partition by a duplicate is detected even when the
number of rows stays the same. -/
theorem duplicate_root_key_rejected :
    let keys := keysForShape (9, 0, [3,3,3])
    let corrupted := keys.take 1 ++ keys.take 1 ++ keys.drop 2
    corrupted.length = keys.length ∧ corrupted.isPerm keys = false := by decide

/-- Every refined key has an actual checked dual or is one of the two exact
pure-cube keys. The conclusion includes the validity test on each dual. -/
theorem expected_refined_key_covered {k : RootPartitionKey} (hk : k ∈ expectedRefinedRootKeys) :
    k ∈ pureCubeKeys ∨
      ∃ c ∈ checkedRootCases, checkedRootKey c = k ∧ rootDualCheck c = true := by
  obtain ⟨⟨top, bottom, parts⟩, hshape, hk⟩ := List.mem_flatMap.mp hk
  by_cases hcoarse : coarseExcludes top bottom parts
  · simp [hcoarse] at hk
  have hrel : (top, bottom, parts) ∈ relevantShapes :=
    List.mem_filter.mpr ⟨hshape, by simp [hcoarse]⟩
  have htag : shapeTag (top, bottom, parts) ∈ relevantShapes.map shapeTag :=
    List.mem_map.mpr ⟨_, hrel, rfl⟩
  have hplan := (List.isPerm_iff.mp root_shape_keys_match).mem_iff.mp htag
  obtain ⟨r, hr, hrTag⟩ := List.mem_map.mp hplan
  have hrShape : r.shape = (top, bottom, parts) :=
    congrArg (fun t : RootPartitionKey => (t.1, t.2.1, t.2.2.1)) hrTag
  have hcomp : k ∈ keysForShape r.shape := by simpa [hrShape, keysForShape, hcoarse] using hk
  have hmatch : List.Perm (keysForShape r.shape) (selectedRootKeys r) :=
    List.isPerm_iff.mp (List.all_eq_true.mp root_ranges_match r hr)
  rcases List.mem_append.mp (hmatch.mem_iff.mp hcomp) with hdual | hcube
  · obtain ⟨c, hc, hck⟩ := List.mem_map.mp hdual
    have harch := selected_root_rows_mem hc
    exact Or.inr ⟨c, harch, hck, List.all_eq_true.mp checkedRootCases_valid c harch⟩
  · exact Or.inl (List.mem_filter.mp hcube).1

end E365M1
