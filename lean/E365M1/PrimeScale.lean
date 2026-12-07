import PaperProofs.PrimeAssignment
import E365M1.Targets

/-! Extend the published source-wise good prime assignment to any scale
bounded below by a fixed positive power of the original shell height. -/
namespace E365M1
open P0365Subquarter

noncomputable section

/-- A bounded prime list and its linear label budget at the prescribed scale. -/
def PositiveScaleSourceAssignment : Prop :=
  ∀ (D : ℕ) (H C σ : ℝ), 0 ≤ H → 0 ≤ C → 0 < σ →
    ∃ (L : ℕ) (X₀ : ℝ), 0 < L ∧ 1 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ R : ℝ, X^σ ≤ R →
      ∃ s : Finset ℕ, s.card = L ∧
        (∀ p ∈ s, Nat.Prime p ∧ R ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2^(L+1)*R) ∧
        (∀ F : SourcePolynomial, F.totalDegree ≤ D →
          (∀ e, |(F.coeff e : ℝ)| ≤ C*X^H) →
          ∀ n b d u v : ℕ, PairSource n b d u v → (n : ℝ) ≤ 2*X →
            nonsingularSource F b d u v →
            firstGoodPrime F b d u v s ∈ s ∧
            goodSourcePrime F b d u v (firstGoodPrime F b d u v s) ∧
            sourceReduction b d u v (firstGoodPrime F b d u v s) ∈
              smoothResidues F (firstGoodPrime F b d u v s)) ∧
        (∀ F : SourcePolynomial, F.totalDegree ≤ D →
          (∑ p ∈ s, ((smoothResidues F p).card : ℝ)) ≤ (L : ℝ)*D*2^(L+1)*R)

theorem positive_scale_source_assignment : PositiveScaleSourceAssignment := by
  intro D H C σ hH hC hσ
  let K : ℝ := H+2*(D:ℝ)+3
  obtain ⟨L,hL⟩ := exists_nat_gt ((K+1)/σ)
  have hLK : K+1<σ*(L:ℝ) := by
    have hh := (div_lt_iff₀ hσ).mp hL
    nlinarith
  have hLpos : 0<L := by
    have hK : 0≤K+1 := by dsimp [K]; positivity
    by_contra hn
    have hz : L=0 := by omega
    simp [hz] at hLK
    linarith
  obtain ⟨xw,hxw,hw⟩ := actual_source_witness D H C hH hC
  refine ⟨L,max xw (max 2 ((2:ℝ)^K)),hLpos,?_,?_⟩
  · exact hxw.trans_le (le_max_left _ _)
  intro X hX R hscale
  have hxw' : xw≤X := (le_max_left _ _).trans hX
  have htwo : (2:ℝ)^K≤X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX1 : 1<X := hxw.trans_le hxw'
  have hX0 : 0<X := by linarith
  have hR : 1≤R := (Real.one_le_rpow hX1.le hσ.le).trans hscale
  have habsorb : (2*X)^K≤X^(K+1) := by
    rw [Real.mul_rpow (by norm_num) hX0.le]
    calc
      _ ≤ X*X^K := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hX0.le _)
      _ = X^(K+1) := by rw [Real.rpow_add hX0 K 1,Real.rpow_one]; ring
  obtain ⟨s,hcard,hs⟩ := bertrand_list L R hR
  refine ⟨s,hcard,hs,?_,?_⟩
  · intro F hD hcoeff n b d u v hsource hn hns
    have hcoeff' : ∀ e, |(F.coeff e:ℝ)|≤C*(2*X)^H := by
      intro e
      exact (hcoeff e).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hX0.le (by linarith) hH) hC)
    obtain ⟨_,hNb,_⟩ := hw (2*X) (by linarith) F hD hcoeff' n b d u v hsource hn hns
    have hprod : (X^σ)^L≤∏ p ∈ s, (p:ℝ) := by
      rw [←hcard,←Finset.prod_const]
      apply Finset.prod_le_prod₀
      · intro p _
        exact Real.rpow_nonneg hX0.le _
      · intro p hp
        exact hscale.trans (hs p hp).2.1
    have hstrict : X^(K+1)<(X^σ)^L := by
      rw [←Real.rpow_mul_natCast hX0.le]
      exact Real.rpow_lt_rpow_of_exponent_lt hX1 hLK
    have hsize : (sourceWitness F D b d u v).natAbs<∏ p ∈ s, p := by
      have hh : ((sourceWitness F D b d u v).natAbs:ℝ)<∏ p ∈ s, (p:ℝ) := by
        simp only [Nat.cast_natAbs,Int.cast_abs]
        exact (hNb.trans_le habsorb).trans (hstrict.trans_le hprod)
      have hcast : ((sourceWitness F D b d u v).natAbs:ℝ)<((∏ p ∈ s, p:ℕ):ℝ) := by
        simpa only [Nat.cast_prod] using hh
      exact_mod_cast hcast
    obtain ⟨hmem,hgood,_⟩ := first_good_assignment F D n b d u v s hsource hns hD
      (fun p hp => (hs p hp).1) hsize
    refine ⟨hmem,hgood,?_⟩
    have hp := (hs _ hmem).1
    simp only [smoothResidues,dite_eq_right hp.ne_zero,Finset.mem_filter,Finset.mem_univ,true_and]
    exact hgood.2
  · intro F hD
    exact smooth_label_budget F D L R s hD hcard (by linarith)
      (fun p hp => ⟨(hs p hp).1,(hs p hp).2.2⟩)


/-- The ambient M1 prime scale satisfies the positive-power hypothesis
uniformly across profiles. -/
theorem ambient_scale_positive_power (X ψ : ℝ) (hX : 1 ≤ X) :
    X^(1/50 : ℝ) ≤ X^(exponent - profileM0 ψ - 1/10000000) := by
  apply Real.rpow_le_rpow_of_exponent_le hX
  unfold exponent profileM0
  nlinarith [sq_nonneg (ψ - 1/3)]

end
end E365M1
