import E365M1.RelationPopulation
import E365M1.StripClearing
import E365M1.OriginalStripWidths

/-! A source-level class payment for the supplementary (4,2) strip. -/
namespace E365M1
open P0365Subquarter
noncomputable section

/-- On the original interval and at the stated prime scale every smooth
class on a rationally irreducible (4,2) curve contains at most 48 starts.
The threshold is fixed before all box, curve and class data. -/
def Strip42SmoothClassCount : Prop :=
  ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ (X ψ B E : ℝ) (M j p : ℕ) (F : SourcePolynomial)
      (S : Finset ℕ) (b d u v : ℕ → ℕ),
      X₀ ≤ X → 49/125 ≤ ψ → ψ ≤ 197/500 → 0 < B → 0 < E → B*E=X^ψ →
      X^(mesh ψ) ≤ M → j ∈ Finset.range (3*M+1) → p.Prime →
      X^(exponent-mesh ψ-1/10000) ≤ p → Irreducible (coarseRationalPolynomial F) →
      (∀ e ∈ F.support, e 0 ≤ 4 ∧ e 1 ≤ 2) → (∃ e ∈ F.support, e 0=4) →
      (∀ n ∈ S, PairSource n (b n) (d n) (u n) (v n)) →
      (∀ n ∈ S, actualRealBox X B E n (b n) (d n)) →
      (∀ n ∈ S, actualDirectInterval (sourceGridLeft B E M j) M (b n) (d n)) →
      (∀ n ∈ S, polynomialValue F (sourcePoint (b n) (d n) (u n) (v n))=0) →
      (∀ n ∈ S, goodSourcePrime F (b n) (d n) (u n) (v n) p) →
      (∀ n ∈ S, ∀ m ∈ S, sourceReduction (b n) (d n) (u n) (v n) p =
        sourceReduction (b m) (d m) (u m) (v m) p) → S.card ≤ 48

theorem strip_42_smooth_class_count : Strip42SmoothClassCount := by
  classical
  obtain ⟨δ,K,hδ,hK,H⟩ := supplement_42_actual_class_relation (1/2) 2 (by norm_num)
  obtain ⟨A,hA,ha⟩ := actual_strip_source_widths δ hδ
  obtain ⟨C,hC,hc⟩ := actual_strip_prime_clearance K hK
  refine ⟨max A C,hA.trans (le_max_left _ _),?_⟩
  intro X ψ B E M j p F S b d u v hX hlo hhi hB hE hBE hM hj hp hscale hir hrect htop
    hs hb hI hF hg hres
  rcases S.eq_empty_or_nonempty with rfl | ⟨n₀,hn₀⟩
  · simp
  have hXA := (le_max_left _ _).trans hX
  have hXC := (le_max_right _ _).trans hX
  have hX1 := hA.trans hXA
  let R := Real.sqrt (B/E)
  have hR : 0 < R := Real.sqrt_pos.2 (div_pos hB hE)
  have hRS : R^2=B/E := Real.sq_sqrt (div_nonneg hB.le hE.le)
  have hm : 1/6 ≤ mesh ψ := by
    have hm := mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ ψ+197/500-2/3 by linarith)
    unfold mesh
    nlinarith
  have hw (n : ℕ) (hn : n ∈ S) := ha X ψ B E R M j n (b n) (d n) (u n) (v n) 1 hXA hm hB hE hR hRS
    hM hj (Or.inl ⟨rfl,hs n hn⟩) (hb n hn) (hI n hn)
  let height (n : ℕ) (i : Fin 9) : ℝ :=
    |(rectangleRow 2 2 (b n) (d n) (u n) (v n) (supplementI i) (supplementJ i) : ℝ)|
  let vals := insert 1 (S.biUnion fun n => Finset.univ.image (height n))
  have hv : vals.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let L := vals.max' hv
  have hL : 1 ≤ L := vals.le_max' _ (Finset.mem_insert_self _ _)
  have hrow (n : ℕ) (hn : n ∈ S) (i : Fin 9) : height n i ≤ L :=
    vals.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨n,hn,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))
  have hf0 : F ≠ 0 := by
    obtain ⟨e,he,_⟩ := htop
    rintro rfl
    simpa using he
  obtain ⟨c,hcz,_,hrel⟩ := H X ψ (999/1000) R (gridSeed M j) L F p S b d u v
    hX1 hlo hhi (by norm_num) hR (hw n₀ hn₀).1 hf0 hrect hp
    (fun n hn => ⟨(hs n hn).2.1,(hs n hn).2.2.1⟩) hF hg hres (fun n hn => (hw n hn).2.1)
    (fun k n hn => (hw n hn).2.2 k) (fun f => hc X ψ B E R p (fun i => (f i).val)
      (fun i => b (f i)) (fun i => d (f i)) (fun i => u (f i)) (fun i => v (f i))
      hXC hlo hhi hB hE hR hRS hBE hscale (fun i => hs _ (f i).property) (fun i => hb _ (f i).property))
    hL hrow
  exact actual_42_relation_population F hir hrect htop S b d u v c hcz hs hF hrel

end
end E365M1
