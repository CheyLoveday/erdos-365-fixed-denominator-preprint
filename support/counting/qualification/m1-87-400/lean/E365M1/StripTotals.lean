import E365M1.StripPopulation
import E365M1.PrimeScale
import PaperProofs.SingularCounts

/-! Sum the actual classes on the supplementary (4,2) cell. The only
cover in the final theorem is the original grid with boundedly many
bounded-degree coarse factors per interval. -/
namespace E365M1
open P0365Subquarter
noncomputable section

def strip42Factor (F : SourcePolynomial) (D : ℕ) (H C X : ℝ) : Prop :=
  F.totalDegree ≤ D ∧ Irreducible (coarseRationalPolynomial F) ∧
  (∀ e ∈ F.support, e 0 ≤ 4 ∧ e 1 ≤ 2) ∧ (∃ e ∈ F.support, e 0=4) ∧
  ∀ e, |(F.coeff e : ℝ)| ≤ C*X^H

private theorem sum_cover {ι : Type} (S : Finset ℕ) (I : Finset ι) (A : ι → Finset ℕ)
    (f : ι → ℝ) (hs : S ⊆ I.biUnion A) (h : ∀ i ∈ I, ((A i).card : ℝ) ≤ f i) :
    (S.card : ℝ) ≤ ∑ i ∈ I, f i := by
  have hc : S.card ≤ ∑ i ∈ I, (A i).card :=
    (Finset.card_le_card hs).trans Finset.card_biUnion_le
  have hcast : (S.card : ℝ) ≤ ∑ i ∈ I, ((A i).card : ℝ) := by exact_mod_cast hc
  exact hcast.trans (Finset.sum_le_sum h)

private theorem mesh_upper (ψ : ℝ) : mesh ψ ≤ 1/5 := by
  unfold mesh
  nlinarith [sq_nonneg (ψ-1/3)]

/-- A bound for every original start on one occurrence, including the
singular sources. The constant and starting height precede the box. -/
def Strip42IntervalCount : Prop :=
  ∀ (D : ℕ) (H C : ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C),
    ∃ X₀ K : ℝ, 1 ≤ X₀ ∧ 0 < K ∧ ∀ (X ψ B E : ℝ) (M j : ℕ) (F : SourcePolynomial)
      (S : Finset ℕ) (b d u v : ℕ → ℕ),
      X₀ ≤ X → 49/125 ≤ ψ → ψ ≤ 197/500 → 0 < B → 0 < E → B*E=X^ψ →
      X^(mesh ψ) ≤ M → j ∈ Finset.range (3*M+1) → strip42Factor F D H C X →
      (∀ n ∈ S, PairSource n (b n) (d n) (u n) (v n)) →
      (∀ n ∈ S, actualRealBox X B E n (b n) (d n)) →
      (∀ n ∈ S, actualDirectInterval (sourceGridLeft B E M j) M (b n) (d n)) →
      (∀ n ∈ S, polynomialValue F (sourcePoint (b n) (d n) (u n) (v n))=0) →
      (S.card : ℝ) ≤ K*X^(exponent-mesh ψ-1/10000)

theorem strip_42_interval_count : Strip42IntervalCount := by
  intro D H C hH hC
  classical
  obtain ⟨L,A,hL,hA,hpr⟩ := positive_scale_source_assignment D H C (1/100) hH hC (by norm_num)
  obtain ⟨B₀,hB₀,hclass⟩ := strip_42_smooth_class_count
  let J : ℝ := (L:ℝ)*D*2^(L+1)
  let σ : ℝ := 2*(D:ℝ)^3
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  refine ⟨max A B₀,σ+48*J+1,hA.le.trans (le_max_left _ _),by positivity,?_⟩
  intro X ψ B E M j F S b d u v hX hlo hhi hB hE hBE hM hj hF hs hb hI hz
  obtain ⟨hD,hir,hrect,htop,hcoeff⟩ := hF
  have hXA := (le_max_left _ _).trans hX
  have hXB := (le_max_right _ _).trans hX
  have hx := hA.le.trans hXA
  let Z := X^(exponent-mesh ψ-1/10000)
  have hscale : X^(1/100 : ℝ) ≤ Z :=
    Real.rpow_le_rpow_of_exponent_le hx (by dsimp [exponent]; linarith [mesh_upper ψ])
  have hZ : 1 ≤ Z := (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/100)).trans hscale
  obtain ⟨s,_,hp,assign,budget⟩ := hpr X hXA Z hscale
  let Sg := S.filter fun n => singularRationalPoint F (sourcePoint (b n) (d n) (u n) (v n))
  let N := S.filter fun n => ¬ singularRationalPoint F (sourcePoint (b n) (d n) (u n) (v n))
  have hNsub : N ⊆ S := Finset.filter_subset _ _
  have hSg : (Sg.card : ℝ) ≤ σ := by
    have h := actual_singular_source_count D F hD hir Sg (by
      intro n hn
      obtain ⟨hn,hz'⟩ := Finset.mem_filter.mp hn
      exact ⟨b n,d n,u n,v n,hs n hn,hz'⟩)
    dsimp [σ]
    exact_mod_cast h
  have lab (n : ℕ) (hn : n ∈ N) := assign F hD hcoeff n (b n) (d n) (u n) (v n)
    (hs n (hNsub hn)) (hb n (hNsub hn)).2.1 (by
      refine ⟨hz n (hNsub hn),?_⟩
      by_contra! h
      exact (Finset.mem_filter.mp hn).2 ⟨hz n (hNsub hn),h⟩)
  let T (p : ℕ) (z : Fin 2 → ZMod p) := N.filter fun n =>
    firstGoodPrime F (b n) (d n) (u n) (v n) s=p ∧ sourceReduction (b n) (d n) (u n) (v n) p=z
  let U (p : ℕ) := (smoothResidues F p).biUnion (T p)
  have hT (p : ℕ) (hp' : p ∈ s) (z : Fin 2 → ZMod p) : (T p z).card ≤ 48 := by
    have sub : T p z ⊆ N := Finset.filter_subset _ _
    have subS : T p z ⊆ S := fun _ hn => hNsub (sub hn)
    apply hclass X ψ B E M j p F (T p z) b d u v hXB hlo hhi hB hE hBE hM hj
      (hp p hp').1 (hp p hp').2.1 hir hrect htop (fun n hn => hs n (subS hn))
      (fun n hn => hb n (subS hn)) (fun n hn => hI n (subS hn)) (fun n hn => hz n (subS hn))
    · intro n hn
      simpa only [(Finset.mem_filter.mp hn).2.1] using (lab n (sub hn)).2.1
    · intro n hn m hm
      exact (Finset.mem_filter.mp hn).2.2.trans (Finset.mem_filter.mp hm).2.2.symm
  have hU (p : ℕ) (hp' : p ∈ s) : ((U p).card : ℝ) ≤ ((smoothResidues F p).card : ℝ)*48 := by
    have h := Finset.card_biUnion_le_card_mul (smoothResidues F p) (T p) 48 (fun z _ => hT p hp' z)
    exact_mod_cast h
  have hcover : N ⊆ s.biUnion U := by
    intro n hn
    obtain ⟨hmem,_,hred⟩ := lab n hn
    exact Finset.mem_biUnion.mpr ⟨_,hmem,Finset.mem_biUnion.mpr ⟨_,hred,Finset.mem_filter.mpr ⟨hn,rfl,rfl⟩⟩⟩
  have hN : (N.card : ℝ) ≤ (J*Z)*48 := by
    apply (sum_cover N s U _ hcover hU).trans
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (budget F hD) (by norm_num)
  have hdis : S.card ≤ Sg.card+N.card := by
    apply (Finset.card_le_card (show S ⊆ Sg∪N from ?_)).trans (Finset.card_union_le Sg N)
    intro n hn
    by_cases h : singularRationalPoint F (sourcePoint (b n) (d n) (u n) (v n))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn,h⟩)
  have hdis' : (S.card : ℝ) ≤ (Sg.card : ℝ)+(N.card : ℝ) := by exact_mod_cast hdis
  change _ ≤ (σ+48*J+1)*Z
  nlinarith [mul_nonneg hσ (sub_nonneg.mpr hZ)]

/-- Original starts assigned to factors in this closed profile cell meet
the 87/400 bound, with one constant before the shell and source population.
A bounded factor list per interval is exactly the coarse producer's output. -/
def Strip42BoxPopulation : Prop :=
  ∀ (D : ℕ) (H C : ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C),
    ∃ X₀ K : ℝ, 1 ≤ X₀ ∧ 0 < K ∧ ∀ (X ψ B E α : ℝ) (S : Finset ℕ) (b d u v : ℕ → ℕ)
      (factors : ℕ → Finset SourcePolynomial),
      X₀ ≤ X → 49/125 ≤ ψ → ψ ≤ 197/500 → 0 < B → 0 < E → B*E=X^ψ → 0 ≤ α → α ≤ 1/10000 →
      (∀ j ∈ Finset.range (3*roundedHeight X ψ α+1), (factors j).card ≤ D ∧
        ∀ F ∈ factors j, strip42Factor F D H C X) →
      (∀ n ∈ S, PairSource n (b n) (d n) (u n) (v n)) →
      (∀ n ∈ S, actualRealBox X B E n (b n) (d n)) →
      (∀ n ∈ S, ∃ j ∈ Finset.range (3*roundedHeight X ψ α+1), ∃ F ∈ factors j,
        actualDirectInterval (sourceGridLeft B E (roundedHeight X ψ α) j) (roundedHeight X ψ α) (b n) (d n) ∧
        polynomialValue F (sourcePoint (b n) (d n) (u n) (v n))=0) →
      (S.card : ℝ) ≤ K*X^exponent

theorem strip_42_box_population : Strip42BoxPopulation := by
  intro D H C hH hC
  classical
  obtain ⟨A,K,hA,hK,Hocc⟩ := strip_42_interval_count D H C hH hC
  refine ⟨A,8*((D : ℝ)+1)*K,hA,by positivity,?_⟩
  intro X ψ B E α S b d u v fs hX hlo hhi hB hE hBE hα hα₁ hfs hs hb hcover
  have hx := hA.trans hX
  have hx₀ := zero_lt_one.trans_le hx
  let M := roundedHeight X ψ α
  let Z := X^(exponent-mesh ψ-1/10000)
  let I := Finset.range (3*M+1)
  have hz : 0 ≤ Z := Real.rpow_nonneg hx₀.le _
  have hm : 0 ≤ mesh ψ := by
    unfold mesh
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hsame : profileM0 ψ=mesh ψ := by unfold profileM0 mesh; ring
  obtain ⟨hM1,hMl,hMu⟩ := rounded_height_bounds X ψ α hx (by linarith) (by linarith) hα
  rw [hsame] at hMl hMu
  have hM : X^(mesh ψ) ≤ (M : ℝ) := (Real.rpow_le_rpow_of_exponent_le hx
    (show mesh ψ ≤ (1+α)*mesh ψ by nlinarith [mul_nonneg hα hm])).trans hMl
  let T (j : ℕ) (F : SourcePolynomial) := S.filter fun n =>
    actualDirectInterval (sourceGridLeft B E M j) M (b n) (d n) ∧
      polynomialValue F (sourcePoint (b n) (d n) (u n) (v n))=0
  let U (j : ℕ) := (fs j).biUnion (T j)
  have hc : S ⊆ I.biUnion U := by
    intro n hn
    obtain ⟨j,hj,F,hF,hi,hz'⟩ := hcover n hn
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_biUnion.mpr ⟨F,hF,Finset.mem_filter.mpr ⟨hn,hi,hz'⟩⟩⟩
  have hU (j : ℕ) (hj : j ∈ I) : ((U j).card : ℝ) ≤ D*(K*Z) := by
    have hT (F : SourcePolynomial) (hF : F ∈ fs j) : ((T j F).card : ℝ) ≤ K*Z :=
      Hocc X ψ B E M j F (T j F) b d u v hX hlo hhi hB hE hBE hM hj ((hfs j hj).2 F hF)
        (fun n hn => hs n (Finset.mem_filter.mp hn).1) (fun n hn => hb n (Finset.mem_filter.mp hn).1)
        (fun n hn => (Finset.mem_filter.mp hn).2.1) (fun n hn => (Finset.mem_filter.mp hn).2.2)
    have h := sum_cover (U j) (fs j) (T j) _ (fun _ hn => hn) hT
    have hcard : ((fs j).card : ℝ) ≤ D := by exact_mod_cast (hfs j hj).1
    simpa using h.trans (by
      simpa using mul_le_mul_of_nonneg_right hcard (mul_nonneg hK.le hz) :
        (∑ _ ∈ fs j, K*Z) ≤ (D : ℝ)*(K*Z))
  have hcount := sum_cover S I U _ hc hU
  have hcardI : (I.card : ℝ) ≤ 4*(M : ℝ) := by
    change ((Finset.range (3*M+1)).card : ℝ) ≤ _
    rw [Finset.card_range]
    push_cast
    change 1 ≤ (M : ℝ) at hM1
    linarith
  have hMZ : (M : ℝ)*Z ≤ 2*X^exponent := by
    calc
      _ ≤ (2*X^((1+α)*mesh ψ))*Z := mul_le_mul_of_nonneg_right hMu hz
      _ = 2*X^((1+α)*mesh ψ+(exponent-mesh ψ-1/10000)) := by
        rw [Real.rpow_add hx₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by
        nlinarith [mul_nonneg hα (sub_nonneg.mpr (mesh_upper ψ))])) (by norm_num)
  have hcount' : (S.card : ℝ) ≤ (I.card : ℝ)*((D : ℝ)*(K*Z)) := by simpa using hcount
  calc
    _ ≤ (4*(M : ℝ))*((D : ℝ)*(K*Z)) :=
      hcount'.trans (mul_le_mul_of_nonneg_right hcardI (by positivity))
    _ = (4*(D : ℝ)*K)*((M : ℝ)*Z) := by ring
    _ ≤ (4*(D : ℝ)*K)*(2*X^exponent) := mul_le_mul_of_nonneg_left hMZ (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg hK.le (Real.rpow_nonneg hx₀.le exponent)]


def original42Population (X ψ B E : ℝ) (S : Finset ℕ) (b d u v : ℕ → ℕ)
    (fs : ℕ → Finset SourcePolynomial) : Finset ℕ := by
  classical
  let M := roundedHeight X ψ (1/10000)
  exact S.filter fun n => ∃ j ∈ Finset.range (3*M+1), ∃ F ∈ fs j,
    (∀ e ∈ F.support, e 0 ≤ 4 ∧ e 1 ≤ 2) ∧ (∃ e ∈ F.support, e 0=4) ∧
    actualDirectInterval (sourceGridLeft B E M j) M (b n) (d n) ∧
    polynomialValue F (sourcePoint (b n) (d n) (u n) (v n))=0

/-- On one and the same bounded factor cover produced from the full finite
set of actual starts, count every start assigned to a factor of first
degree four and second degree at most two. -/
def OriginalStrip42Payment : Prop :=
  ∃ (D N : ℕ) (H K X₀ : ℝ), 0 < D ∧ 0 < H ∧ 0 < K ∧ 32 ≤ X₀ ∧
      ∀ (X ψ B E : ℝ) (S : Finset ℕ) (b d u v : ℕ → ℕ),
        X₀ ≤ X → 49/125 ≤ ψ → ψ ≤ 197/500 → 0 < B → 0 < E → B*E=X^ψ →
        (∀ n ∈ S, PairSource n (b n) (d n) (u n) (v n)) →
        (∀ n ∈ S, actualRealBox X B E n (b n) (d n)) →
        let M := roundedHeight X ψ (1/10000)
        ∃ fs : ℕ → Finset SourcePolynomial,
          (∀ j ∈ Finset.range (3*M+1), (fs j).card ≤ D ∧
            ∀ F ∈ fs j, 0 < F.totalDegree ∧ F.totalDegree ≤ D ∧ coarseIntegralPrimitive F ∧
              Irreducible (coarseRationalPolynomial F) ∧ ∀ e, |(F.coeff e : ℝ)| ≤ H*X^N) ∧
          (∀ n ∈ S, ∃ j ∈ Finset.range (3*M+1), ∃ F ∈ fs j,
            actualDirectInterval (sourceGridLeft B E M j) M (b n) (d n) ∧
            polynomialValue F (sourcePoint (b n) (d n) (u n) (v n))=0) ∧
          ((original42Population X ψ B E S b d u v fs).card : ℝ) ≤ K*X^exponent

theorem original_strip_42_payment : OriginalStrip42Payment := by
  classical
  obtain ⟨D,N,hD,H,A,hH,hA,cover⟩ := compact_indexed_occurrence_cover (1/10000) (by norm_num) (by norm_num)
  obtain ⟨A',K,hA',hK,payment⟩ := strip_42_box_population D N H (by positivity) hH.le
  refine ⟨D,N,H,K,max A A',hD,hH,hK,hA.trans (le_max_left _ _),?_⟩
  intro X ψ B E S b d u v hX hlo hhi hB hE hBE hs hb M
  have hψlo : productCutoff/2 ≤ ψ := (by norm_num [productCutoff] : productCutoff/2 ≤ 49/125).trans hlo
  have hψhi : ψ ≤ (2/3)*(1-productCutoff/2) := hhi.trans (by norm_num [productCutoff])
  obtain ⟨fs,hfs,hcov⟩ := cover X ψ B E ((le_max_left _ _).trans hX) hψlo hψhi hB hE hBE S b d u v hs hb
  refine ⟨fs,hfs,hcov,?_⟩
  let T := original42Population X ψ B E S b d u v fs
  let g (j : ℕ) := (fs j).filter fun F => (∀ e ∈ F.support, e 0 ≤ 4 ∧ e 1 ≤ 2) ∧ (∃ e ∈ F.support, e 0=4)
  have sub : T ⊆ S := by
    intro n hn
    simp only [T,original42Population,Finset.mem_filter] at hn
    exact hn.1
  refine payment X ψ B E (1/10000) T b d u v g ((le_max_right _ _).trans hX)
    hlo hhi hB hE hBE (by norm_num) le_rfl ?_ (fun n hn => hs n (sub hn)) (fun n hn => hb n (sub hn)) ?_
  · intro j hj
    refine ⟨(Finset.card_le_card (Finset.filter_subset _ _)).trans (hfs j hj).1,?_⟩
    intro F hF
    obtain ⟨hF,hrect,htop⟩ := Finset.mem_filter.mp hF
    obtain ⟨_,hdeg,_,hi,height⟩ := (hfs j hj).2 F hF
    exact ⟨hdeg,hi,hrect,htop,fun e => by simpa only [Real.rpow_natCast] using height e⟩
  · intro n hn
    simp only [T,original42Population,Finset.mem_filter] at hn
    obtain ⟨j,hj,F,hF,hrect,htop,hi,hz⟩ := hn.2
    exact ⟨j,hj,F,Finset.mem_filter.mpr ⟨hF,hrect,htop⟩,hi,hz⟩

end
end E365M1
