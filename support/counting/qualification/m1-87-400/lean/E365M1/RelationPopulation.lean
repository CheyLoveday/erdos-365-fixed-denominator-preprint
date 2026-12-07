import E365M1.FirstProfileMinor
import E365M1.ProperIntersection
import PaperTargets.FactorInventory
import Mathlib.Algebra.MvPolynomial.Equiv

/-! A shared nine-column relation gives a uniform cardinal bound on the
original starts on an irreducible (4,2) factor. Eliminate the first
coordinate so the strict outer-degree comparison proves independence. -/
namespace E365M1
open P0365Subquarter Polynomial
noncomputable section
private abbrev Bivar := Polynomial (Polynomial ℚ)
private def outerFirst : MvPolynomial (Fin 2) ℚ ≃+* Bivar :=
  (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingEquiv)
private def ex (i j : ℕ) := (Finsupp.single (default : Fin 1) j).cons i
private def toB (F : SourcePolynomial) := outerFirst (coarseRationalPolynomial F)

private theorem coordinates (i j : ℕ) : ex i j 0 = i ∧ ex i j 1 = j := by
  simp [ex,Finsupp.cons]

private theorem source_coeff (F : SourcePolynomial) (i j : ℕ) :
    ((toB F).coeff i).coeff j = (F.coeff (ex i j) : ℚ) := by
  change (((MvPolynomial.finSuccEquiv ℚ 1 (coarseRationalPolynomial F)).map
    (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingEquiv.toRingHom).coeff i).coeff j = _
  rw [coeff_map]
  change ((MvPolynomial.uniqueAlgEquiv ℚ (Fin 1))
    ((MvPolynomial.finSuccEquiv ℚ 1 (coarseRationalPolynomial F)).coeff i)).coeff j = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv,MvPolynomial.finSuccEquiv_coeff_coeff]
  simp only [coarseRationalPolynomial, MvPolynomial.coeff_map, Int.coe_castRingHom, ex]

private theorem source_eval (F : SourcePolynomial) (s t : ℚ) :
    (toB F).evalEval t s = polynomialValue F ![s,t] := by
  have hh : (Polynomial.evalEvalRingHom t s).comp outerFirst.toRingHom =
      MvPolynomial.eval₂Hom (RingHom.id ℚ) ![s,t] := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [outerFirst, MvPolynomial.finSuccEquiv_apply, MvPolynomial.uniqueAlgEquiv_apply]
    · intro k
      fin_cases k
      · simp [outerFirst,MvPolynomial.finSuccEquiv_X_zero]
      · have h₁ : outerFirst (MvPolynomial.X (1 : Fin 2)) = Polynomial.C (Polynomial.X : Polynomial ℚ) := by
          change Polynomial.map (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingEquiv.toRingHom
            (MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X ((0 : Fin 1).succ))) = _
          rw [MvPolynomial.finSuccEquiv_X_succ,Polynomial.map_C]
          simp [MvPolynomial.uniqueAlgEquiv_apply]
        change (outerFirst (MvPolynomial.X (1 : Fin 2))).evalEval t s =
          MvPolynomial.eval₂ (RingHom.id ℚ) ![s,t] (MvPolynomial.X (1 : Fin 2))
        rw [h₁,Polynomial.evalEval_C,Polynomial.eval_X]
        simp
  have he := congrArg (fun h : MvPolynomial (Fin 2) ℚ →+* ℚ => h (coarseRationalPolynomial F)) hh
  change (toB F).evalEval t s = MvPolynomial.eval ![s,t] (coarseRationalPolynomial F) at he
  exact he.trans (MvPolynomial.eval₂_eq_eval_map _ _ _).symm

private def relation (c : Fin 9 → ℤ) : Bivar :=
  ∑ j, monomial (supplementI j) (monomial (supplementJ j) (c j : ℚ))

private theorem relation_coeff (c : Fin 9 → ℤ) (j : Fin 9) :
    ((relation c).coeff (supplementI j)).coeff (supplementJ j) = (c j : ℚ) := by
  simp only [relation,finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · simp [coeff_monomial]
  · intro t _ h
    by_cases hI : supplementI t = supplementI j
    · have hJ : supplementJ t ≠ supplementJ j := by
        intro hj
        apply h
        apply Fin.ext
        unfold supplementI at hI
        unfold supplementJ at hj
        omega
      simp [coeff_monomial,hI,hJ,Ne.symm hJ]
    · simp [coeff_monomial,hI,Ne.symm hI]
  · simp

private theorem relation_degrees (c : Fin 9 → ℤ) :
    (relation c).natDegree ≤ 2 ∧ ∀ k, ((relation c).coeff k).natDegree ≤ 2 := by
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_monomial_le _).trans (show supplementI j ≤ 2 by fin_cases j <;> decide)
  · intro k
    simp only [relation,finsetSum_coeff]
    apply natDegree_sum_le_of_forall_le
    intro j _
    rw [coeff_monomial]
    split_ifs
    · exact (natDegree_monomial_le _).trans (show supplementJ j ≤ 2 by fin_cases j <;> decide)
    · simp

private theorem relation_eval (b d u v : ℕ) (hd : 0 < d) (hu : 0 < u) (c : Fin 9 → ℤ)
    (hz : ∑ j, rectangleRow 2 2 b d u v (supplementI j) (supplementJ j)*c j = 0) :
    (relation c).evalEval ((v : ℚ)/u) ((b : ℚ)/d) = 0 := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  have clear (a z : ℚ) (hz : z ≠ 0) (i : ℕ) (hi : i ≤ 2) :
      z^2*(a/z)^i = a^i*z^(2-i) := by
    have he : z^2=z^i*z^(2-i) := by rw [←pow_add,Nat.add_sub_of_le hi]
    rw [he,div_pow]
    field_simp [pow_ne_zero i hz]
    <;> ring
  have hterm (j : Fin 9) : (d : ℚ)^2*(u : ℚ)^2*
      (monomial (supplementI j) (monomial (supplementJ j) (c j : ℚ))).evalEval
        ((v : ℚ)/u) ((b : ℚ)/d) =
      ((rectangleRow 2 2 b d u v (supplementI j) (supplementJ j) : ℤ) : ℚ)*(c j : ℚ) := by
    calc
      _ = (c j : ℚ) * ((d : ℚ)^2*((b : ℚ)/d)^(supplementI j)) *
          ((u : ℚ)^2*((v : ℚ)/u)^(supplementJ j)) := by
        simp only [← C_mul_X_pow_eq_monomial,evalEval_mul,evalEval_C,eval_mul,eval_C,eval_pow,
          eval_X,evalEval_pow,evalEval_X]
        ring
      _ = _ := by
        rw [clear _ _ hdq _ (show supplementI j ≤ 2 by fin_cases j <;> decide),
          clear _ _ huq _ (show supplementJ j ≤ 2 by fin_cases j <;> decide)]
        simp only [rectangleRow, Int.cast_mul,Int.cast_natCast,Int.cast_pow]
        ring
  have cle : (d : ℚ)^2*(u : ℚ)^2*(relation c).evalEval ((v : ℚ)/u) ((b : ℚ)/d) = 0 := by
    unfold relation
    rw [evalEval_finsetSum,Finset.mul_sum]
    simp_rw [hterm]
    exact_mod_cast hz
  exact (mul_eq_zero.mp cle).resolve_left (by positivity)

/-- Every independent (2,2) relation on an actual (4,2) class leaves at
most 48 original starts, including small classes and repeated coordinates. -/
theorem actual_42_relation_population (F : SourcePolynomial)
    (hir : Irreducible (coarseRationalPolynomial F))
    (hrect : ∀ e ∈ F.support, e 0 ≤ 4 ∧ e 1 ≤ 2) (htop : ∃ e ∈ F.support, e 0=4)
    (S : Finset ℕ) (b d u v : ℕ → ℕ) (c : Fin 9 → ℤ) (hc : c ≠ 0)
    (hs : ∀ n ∈ S, PairSource n (b n) (d n) (u n) (v n))
    (hf : ∀ n ∈ S, polynomialValue F (sourcePoint (b n) (d n) (u n) (v n)) = 0)
    (hr : ∀ n ∈ S, ∑ j, rectangleRow 2 2 (b n) (d n) (u n) (v n)
      (supplementI j) (supplementJ j)*c j = 0) : S.card ≤ 48 := by
  have hz (i j : ℕ) (hout : 4 < i ∨ 2 < j) : F.coeff (ex i j)=0 := by
    by_contra h
    obtain ⟨hi,hj⟩ := hrect _ (MvPolynomial.mem_support_iff.mpr h)
    rw [(coordinates i j).1] at hi
    rw [(coordinates i j).2] at hj
    omega
  have hP : (toB F).natDegree=4 := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      ext j
      rw [source_coeff,hz _ _ (Or.inl hi)]
      simp
    · obtain ⟨e,he,he₀⟩ := htop
      have h : ex 4 (e 1) = e := by ext k; fin_cases k <;> simp [ex,Finsupp.cons,he₀]
      apply le_natDegree_of_ne_zero
      intro h0
      have hbad := congrArg (fun p : Polynomial ℚ => p.coeff (e 1)) h0
      rw [source_coeff,h] at hbad
      apply MvPolynomial.mem_support_iff.mp he
      simp only [coeff_zero] at hbad
      exact_mod_cast hbad
  have hdeg (i : ℕ) : ((toB F).coeff i).natDegree ≤ 2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [source_coeff,hz _ _ (Or.inr hj)]
    simp
  obtain ⟨hQ,hdegQ⟩ := relation_degrees c
  have hne : relation c ≠ 0 := by
    intro h
    apply hc
    funext j
    have hj := relation_coeff c j
    rw [h] at hj
    simpa using hj.symm
  have hdiv : ¬ toB F ∣ relation c := by
    intro h
    have := natDegree_le_of_dvd h hne
    omega
  have bound := proper_intersection_source_count (toB F) (relation c) 2
    (hir.map outerFirst) (by omega) hdiv hdeg hdegQ S b d u v hs (by
      intro n hn
      refine ⟨(source_eval _ _ _).trans (hf n hn),?_⟩
      exact relation_eval _ _ _ _ (hs n hn).2.1 (hs n hn).2.2.1 c (hr n hn))
  rw [hP] at bound
  omega

end
end E365M1
