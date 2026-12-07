import E365M1.QuarticProductHeight
import E365M1.SievePanel

/-! The conditional square sieve on every translated integer interval,
with its bad primes produced from the original integral quartic. -/
namespace E365M1
open Polynomial Filter
noncomputable section

private theorem product_size (X A : ℝ) (hX : 2 ≤ X) (hA : 0 ≤ A) (H N : ℕ)
    (hH : (H:ℝ) ≤ X^A) (hN : N ≤ 2*(80*H)^2*(5040*(4*(80*H)+1)^7)) :
    ((2*N : ℕ) : ℝ) ≤ X^(110+9*A) := by
  let Y := X^A
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) hA
  have hx : 0 < X := by linarith
  have hn : (N:ℝ) ≤ 2*(80*(H:ℝ))^2*(5040*(4*(80*H)+1)^7) := by exact_mod_cast hN
  have h1 : 80*(H:ℝ) ≤ 80*Y := by dsimp [Y]; linarith
  have h2 : 4*(80*(H:ℝ))+1 ≤ 321*Y := by linarith
  have hconst : (4:ℝ)*80^2*5040*321^7 ≤ X^110 := by
    calc
      _ ≤ (2 : ℝ)^110 := by norm_num
      _ ≤ X^110 := pow_le_pow_left₀ (by norm_num) hX _
  have hlast : X^(110+9*A) = (X^110 : ℝ)*Y^9 := by
    rw [Real.rpow_add hx,mul_comm (9:ℝ) A,Real.rpow_mul hx.le]
    norm_num [Y]
  rw [hlast,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ 2*(2*(80*(H:ℝ))^2*(5040*(4*(80*H)+1)^7)) := mul_le_mul_of_nonneg_left hn (by norm_num)
    _ ≤ 2*(2*(80*Y)^2*(5040*(321*Y)^7)) := by gcongr
    _ = (4*80^2*5040*321^7)*Y^9 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hconst (by positivity)

private theorem value_size (X A : ℝ) (hX : 2 ≤ X) (hA : 0 ≤ A) (P : Polynomial ℤ)
    (hD : P.natDegree ≤ 4) (H : ℕ) (hH : (H:ℝ) ≤ X^A)
    (hc : ∀ i, (P.coeff i).natAbs ≤ H) (n : ℤ) (hn : (n.natAbs : ℝ) ≤ X^A) :
    ((P.eval n).natAbs : ℝ) ≤ X^(110+9*A) := by
  let Y := X^A
  have hx : 0 < X := by linarith
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) hA
  have hh (i : ℕ) (hm : i ∈ Finset.range 5) :
      (((P.coeff i*n^i).natAbs : ℕ) : ℝ) ≤ Y^5 := by
    rw [Int.natAbs_mul,Int.natAbs_pow,Nat.cast_mul,Nat.cast_pow]
    have hci : (((P.coeff i).natAbs : ℕ) : ℝ) ≤ Y := (by exact_mod_cast hc i : (((P.coeff i).natAbs : ℕ) : ℝ) ≤ (H:ℝ)).trans hH
    have hni : (n.natAbs : ℝ)^i ≤ Y^4 :=
      (pow_le_pow_left₀ (by positivity) hn _).trans (pow_le_pow_right₀ hY (by have := Finset.mem_range.mp hm; omega))
    calc
      _ ≤ Y*Y^4 := mul_le_mul hci hni (by positivity) (zero_le_one.trans hY)
      _ = _ := by ring
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree < 5 by omega)]
  have hnat := Int.natAbs_sum_le (Finset.range 5) (fun i => P.coeff i*n^i)
  have hreal : ((∑ i ∈ Finset.range 5, P.coeff i*n^i).natAbs : ℝ) ≤ ∑ i ∈ Finset.range 5, (((P.coeff i*n^i).natAbs : ℕ) : ℝ) := by exact_mod_cast hnat
  calc
    _ ≤ ∑ _i ∈ Finset.range 5, Y^5 := hreal.trans (Finset.sum_le_sum hh)
    _ = 5*Y^5 := by simp
    _ ≤ X^(110:ℕ)*Y^9 := by
      have hx5 : (5:ℝ) ≤ X^(110:ℕ) := (show (5:ℝ) ≤ 2^(110:ℕ) by norm_num).trans (pow_le_pow_left₀ (by norm_num) hX _)
      exact mul_le_mul hx5 (pow_le_pow_right₀ hY (by decide)) (by positivity) (by positivity)
    _ = X^(110+9*A) := by
      rw [Real.rpow_add hx,mul_comm (9:ℝ) A,Real.rpow_mul hx.le]
      norm_num [Y]

private theorem interval_square_count (hE : SquarefreeQuarticCharacterBound)
    (δ A : ℝ) (hδ : 0 < δ) (hA : 0 ≤ A) :
    ∃ x₀ C : ℝ, 2 ≤ x₀ ∧ 0 < C ∧ ∀ X : ℝ, x₀ ≤ X →
      ∀ (P : Polynomial ℤ), P.natDegree ≤ 4 →
        (∀ t : ℂ, ∀ S : Polynomial ℂ, P.map (Int.castRingHom ℂ) ≠ Polynomial.C t*S^2) →
      ∀ (H : ℕ), ((H : ℝ) ≤ X^A) → (∀ i, (P.coeff i).natAbs ≤ H) →
      ∀ (a : ℤ) (L : ℕ), X^δ ≤ L →
        (∀ n ∈ integerInterval a L, (n.natAbs : ℝ) ≤ X^A) →
        (((integerInterval a L).filter (fun n => IsSquare (P.eval n))).card : ℝ) ≤
          C*Real.sqrt L*(1+Real.log (256*L)) := by
  classical
  obtain ⟨B,hB,hcorr⟩ := good_integer_quartic_correlation hE
  let T := 110+9*A
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨x₀,hx₀,hpanel⟩ := square_value_count_with_good_panel δ T hδ hT
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨x₀,4+4*(2/(Real.log 2)+33*B),hx₀,by positivity,?_⟩
  intro X hX P hD hns H hH hc a L hL hI
  obtain ⟨N,hN,hNH,hgood⟩ := polynomial_height_good_quartic_product P hD hns H hc
  have hX2 := hx₀.trans hX
  have hL1 : (1:ℝ) < L := (Real.one_lt_rpow (by linarith : 1 < X) hδ).trans_le hL
  let R := Real.sqrt (L:ℝ)
  have hR1 : 1 < R := by simpa only [R,Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hL1
  have hR : 0 < R := zero_lt_one.trans hR1
  have hsq : R^2=L := Real.sq_sqrt (by positivity)
  let Z := 1 + Real.log (256*(L:ℝ))
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith [Real.log_nonneg (by linarith : 1 ≤ 256*(L:ℝ))]
  have hz' : 0 < Z := zero_lt_one.trans_le hZ
  let I := integerInterval a L
  let S := I.filter fun n => IsSquare (P.eval n) ∧ P.eval n ≠ 0
  have hNz := product_size X A hX2 hA H N hH hNH
  have hbound := hpanel X L hX hL (2*N) (by omega) hNz P I S (33*B*R*Z) (Finset.filter_subset _ _) (by positivity)
    (by intro n hn; obtain ⟨hn,hs,hne⟩ := Finset.mem_filter.mp hn; exact ⟨hne,hs,value_size X A hX2 hA P hD H hH hc n (hI n hn)⟩) (by
      intro p q hp hq hne hpl hpu hql hqu hpd hqd
      letI : Fact p.Prime := ⟨hp⟩
      letI : Fact q.Prime := ⟨hq⟩
      have ho (s : ℕ) (hs : s.Prime) (hno : ¬s ∣ 2*N) : Odd s := hs.odd_of_ne_two (fun h => hno (h ▸ dvd_mul_right _ _))
      have gd (s : ℕ) [Fact s.Prime] (hno : ¬s ∣ 2*N) : goodQuarticReduction P s :=
        hgood s (Fact.out : s.Prime) (fun h => hno (h.trans (dvd_mul_left _ _)))
      have h := hcorr P p q (ho p hp hpd) (ho q hq hqd) ((Nat.coprime_primes hp hq).mpr hne) (gd p hpd) (gd q hqd) a L
      let z := (p:ℝ)*q
      have hlow : R*R ≤ z := mul_le_mul hpl.le hql.le hR.le (by positivity)
      have hupp : z ≤ (16*R)*(16*R) := mul_le_mul hpu hqu (by positivity) (by positivity)
      have hzlo : R ≤ Real.sqrt z := (Real.le_sqrt (by positivity) (by positivity)).mpr (by nlinarith only [hlow])
      have hzhi : Real.sqrt z ≤ 16*R := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith only [hupp]⟩
      have hlog : 1+Real.log z ≤ Z := by
        change 1+Real.log z ≤ 1+Real.log (256*(L:ℝ))
        apply add_le_add_right
        apply Real.log_le_log (show 0 < z from mul_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hq.pos))
        nlinarith only [hupp,hsq]
      have hdiv : (L:ℝ)/Real.sqrt z ≤ R := (div_le_iff₀ (hR.trans_le hzlo)).mpr (by nlinarith [mul_le_mul_of_nonneg_left hzlo hR.le])
      have hterm : 2*Real.sqrt z*(1+Real.log z) ≤ (2*(16*R))*Z :=
        mul_le_mul_of_nonneg_left hlog (by positivity) |>.trans (mul_le_mul_of_nonneg_right (by linarith) hz'.le)
      change (∑ n ∈ integerInterval a L, squareCharacter p (P.eval n)*squareCharacter q (P.eval n)) ≤ _
      apply (le_abs_self _).trans (h.trans _)
      change B*((L:ℝ)/Real.sqrt z + 2*Real.sqrt z*(1+Real.log z)) ≤ _
      have hrz : R ≤ R*Z := le_mul_of_one_le_right hR.le hZ
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hdiv hterm) hB.le,mul_le_mul_of_nonneg_left hrz hB.le])
  change (S.card:ℝ) ≤ 4*((I.card:ℝ)/(Real.log 2*R/(2*Real.log R)) + 33*B*R*Z) at hbound
  have hcardI : I.card=L := by
    change (integerInterval a L).card = L
    rw [integerInterval_eq_Ico a L,Int.card_Ico]
    simp
  have hlogR : 0 < Real.log R := Real.log_pos hR1
  have hlR : Real.log R ≤ Z := by
    have h := Real.log_le_log hR (show R ≤ 256*(L:ℝ) by nlinarith [hsq,mul_nonneg hR.le (sub_nonneg.mpr hR1.le)])
    dsimp [Z]; linarith
  have hd : ((I.card:ℝ)/(Real.log 2*R/(2*Real.log R))) ≤ 2/(Real.log 2)*R*Z := by
    rw [hcardI,← hsq]
    calc
      _ = 2/Real.log 2*R*Real.log R := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlR (by positivity)
  have hP0 : P ≠ 0 := by rintro rfl; exact hns 0 0 (by simp)
  let V := I.filter fun n => IsSquare (P.eval n)
  have hsub : V ⊆ S ∪ P.roots.toFinset := by
    intro n hn
    obtain ⟨hn,hv⟩ := Finset.mem_filter.mp hn
    by_cases hx : P.eval n = 0
    · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hP0).mpr hx))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,hv,hx⟩)
  have hv := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hvr : (V.card:ℝ) ≤ (S.card:ℝ)+4 := by
    exact_mod_cast hv.trans (Nat.add_le_add_left (((Multiset.toFinset_card_le _).trans (card_roots' P)).trans hD) _)
  have hrz : 1 ≤ R*Z := one_le_mul_of_one_le_of_one_le hR1.le hZ
  change (V.card:ℝ) ≤ (4+4*(2/Real.log 2+33*B))*R*Z
  nlinarith only [hvr,hbound,hd,hrz]

/-- E03 implies a uniform square-value bound on the whole translated
interval, including all integral roots and intervals below the sieve scale. -/
theorem quartic_square_values_on_interval (hE : SquarefreeQuarticCharacterBound)
    (ε A : ℝ) (hε : 0 < ε) (hA : 0 ≤ A) :
    ∃ x₀ C : ℝ, 2 ≤ x₀ ∧ 0 < C ∧ ∀ X : ℝ, x₀ ≤ X →
      ∀ (P : Polynomial ℤ), P.natDegree ≤ 4 →
        (∀ t : ℂ, ∀ S : Polynomial ℂ, P.map (Int.castRingHom ℂ) ≠ Polynomial.C t*S^2) →
      ∀ (H : ℕ), ((H : ℝ) ≤ X^A) → (∀ i, (P.coeff i).natAbs ≤ H) →
      ∀ (a : ℤ) (L : ℕ), (L:ℝ) ≤ X^A →
        (∀ n ∈ integerInterval a L, (n.natAbs : ℝ) ≤ X^A) →
        (((integerInterval a L).filter (fun n => IsSquare (P.eval n))).card : ℝ) ≤
          C*X^ε*(1+Real.sqrt L) := by
  classical
  obtain ⟨x₀,C,hx₀,hC,ht⟩ := interval_square_count hE ε A hε hA
  obtain ⟨x₁,hx₁⟩ := eventually_atTop.mp ((isLittleO_log_rpow_atTop hε).bound (by norm_num : (0:ℝ)<1))
  let D := 1+Real.log 256+A
  have hD : 1 ≤ D := by dsimp [D]; linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 256)]
  refine ⟨max x₀ x₁,1+C*D,hx₀.trans (le_max_left _ _),by positivity [zero_lt_one.trans_le hD],?_⟩
  intro X hX P hd hns H hH hc a L hl hI
  have hX' := (le_max_left _ _).trans hX
  have hX2 := hx₀.trans hX'
  have hx : 0 < X := by linarith
  have hx1 : 1 ≤ X^ε := Real.one_le_rpow (by linarith) hε.le
  by_cases hL : X^ε ≤ L
  · have hg := ht X hX' P hd hns H hH hc a L hL hI
    have hlpos : 0 < (L:ℝ) := zero_lt_one.trans_le (hx1.trans hL)
    have hlog := hx₁ X ((le_max_right _ _).trans hX)
    change ‖Real.log X‖ ≤ (1:ℝ)*‖X^ε‖ at hlog
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by linarith)),Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hx _),one_mul] at hlog
    have hlogL := Real.log_le_log hlpos hl
    rw [Real.log_rpow hx] at hlogL
    have hz : 1+Real.log (256*(L:ℝ)) ≤ D*X^ε := by
      rw [Real.log_mul (by norm_num) hlpos.ne']
      dsimp [D]
      nlinarith only [hlogL,mul_le_mul_of_nonneg_left hlog hA,hx1,mul_le_mul_of_nonneg_left hx1 (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 256))]
    apply hg.trans
    have hm := mul_le_mul_of_nonneg_left hz (mul_nonneg hC.le (Real.sqrt_nonneg (L:ℝ)))
    nlinarith [mul_nonneg (mul_nonneg hC.le (zero_le_one.trans hD)) (Real.rpow_nonneg hx.le ε),mul_nonneg (Real.rpow_nonneg hx.le ε) (Real.sqrt_nonneg (L:ℝ))]
  · have hcl : ((integerInterval a L).card : ℝ) = L := by
      rw [integerInterval_eq_Ico a L,Int.card_Ico]
      simp
    have hcard : (((integerInterval a L).filter (fun n => IsSquare (P.eval n))).card : ℝ) ≤ L := by
      rw [← hcl]
      exact_mod_cast Finset.card_filter_le (integerInterval a L) (fun n => IsSquare (P.eval n))
    have hfac : 1 ≤ 1+C*D := by nlinarith [mul_nonneg hC.le (zero_le_one.trans hD)]
    exact (hcard.trans (lt_of_not_ge hL).le).trans (by nlinarith [mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg hx.le ε),mul_nonneg (mul_nonneg (zero_le_one.trans hfac) (Real.rpow_nonneg hx.le ε)) (Real.sqrt_nonneg (L:ℝ))])

end
end E365M1
