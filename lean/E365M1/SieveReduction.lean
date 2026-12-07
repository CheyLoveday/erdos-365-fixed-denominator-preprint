import E365M1.IntervalCorrelation
import E365M1.SievePrimes

/-! On good reductions, removal of square factors costs at most their
number of distinct roots at every frequency. The completed interval then
controls the actual integer Legendre correlations of the square sieve. -/
namespace E365M1
open Polynomial
noncomputable section

def goodQuarticReduction (P : Polynomial ℤ) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (a : ZMod p) (J Q : Polynomial (ZMod p)), a ≠ 0 ∧ Q ≠ 0 ∧ Q.natDegree ≤ 4 ∧
    Squarefree J ∧ 0 < J.natDegree ∧ J.natDegree ≤ 4 ∧
    P.map (Int.castRingHom (ZMod p)) = C a*J*Q^2

private theorem char_bound {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ‖(quadraticChar (ZMod p) a : ℂ)‖ ≤ 1 := by
  by_cases hz : a=0
  · simp [hz,quadraticChar_zero]
  · rcases quadraticChar_dichotomy hz with h | h <;> simp [h]

private theorem reduced_dft (p : ℕ) [Fact p.Prime] (P : Polynomial ℤ) (hgood : goodQuarticReduction P p)
    (B : ℝ) (hB : 0 ≤ B) (H : ∀ J : Polynomial (ZMod p), Squarefree J → 0 < J.natDegree →
      J.natDegree ≤ 4 → ∀ k : ZMod p,
        ‖ZMod.dft (fun t : ZMod p => (quadraticChar (ZMod p) (J.eval t) : ℂ)) k‖ ≤ B*Real.sqrt p)
    (k : ZMod p) :
    ‖ZMod.dft (fun t : ZMod p => (quadraticChar (ZMod p)
      ((P.map (Int.castRingHom (ZMod p))).eval t) : ℂ)) k‖ ≤ (B+4)*Real.sqrt p := by
  classical
  obtain ⟨a,J,Q,ha,hQ,hD,hJ,hj,hj',hfac⟩ := hgood
  let c : ℂ := quadraticChar (ZMod p) a
  let f (t : ZMod p) : ℂ := quadraticChar (ZMod p) ((P.map (Int.castRingHom (ZMod p))).eval t)
  let g (t : ZMod p) : ℂ := quadraticChar (ZMod p) (J.eval t)
  let R := Q.roots.toFinset
  have hcard : R.card ≤ 4 := ((Multiset.toFinset_card_le _).trans (card_roots' Q)).trans hD
  have hc : ‖c‖ ≤ 1 := char_bound _
  have ht (t : ZMod p) : ‖f t - c*g t‖ ≤ if t ∈ R then 1 else 0 := by
    have hr : t ∈ R ↔ Q.eval t=0 := Multiset.mem_toFinset.trans (mem_roots hQ)
    change ‖(_ : ℂ) - c*g t‖ ≤ _
    by_cases h : Q.eval t=0
    · rw [if_pos (hr.mpr h)]
      have h0 : f t=0 := by simp [f,hfac,h,quadraticChar_zero]
      rw [h0,zero_sub,norm_neg,norm_mul]
      simpa only [one_mul] using mul_le_mul hc (show ‖g t‖ ≤ 1 from char_bound _) (norm_nonneg _) zero_le_one
    · rw [if_neg (fun hz => h (hr.mp hz))]
      have he : f t=c*g t := by
        simp only [f,c,g,hfac,eval_mul,eval_C,eval_pow,map_mul,quadraticChar_sq_one' h,mul_one,Int.cast_mul,Int.cast_one]
      simp [he]
  have he : ZMod.dft f k - c*ZMod.dft g k =
      ∑ t : ZMod p, ZMod.stdAddChar (-(t*k))*(f t-c*g t) := by
    simp only [ZMod.dft_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  have hdiff : ‖ZMod.dft f k - c*ZMod.dft g k‖ ≤ 4 := by
    rw [he]
    calc
      _ ≤ ∑ t : ZMod p, (if t ∈ R then (1 : ℝ) else 0) := by
        apply norm_sum_le_of_le
        intro t _
        rw [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul]
        exact ht t
      _ = R.card := by simp
      _ ≤ 4 := by exact_mod_cast hcard
  have hg : ‖c*ZMod.dft g k‖ ≤ B*Real.sqrt p := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul hc (show ‖ZMod.dft g k‖ ≤ B*Real.sqrt p from H J hJ hj hj' k) (norm_nonneg _) zero_le_one
  have hp : 1 ≤ Real.sqrt (p:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (Fact.out : p.Prime).one_le)
  change ‖ZMod.dft f k‖ ≤ _
  have htriangle := norm_sub_le_norm_sub_add_norm_sub (ZMod.dft f k) (c*ZMod.dft g k) 0
  simp only [sub_zero] at htriangle
  nlinarith only [htriangle,hdiff,hg,hp]

def GoodIntegerQuarticCorrelation : Prop :=
  ∀ (_ : SquarefreeQuarticCharacterBound), ∃ A : ℝ, 0 < A ∧ ∀ (P : Polynomial ℤ)
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime], Odd p → Odd q → p.Coprime q →
    goodQuarticReduction P p → goodQuarticReduction P q → ∀ (a : ℤ) (L : ℕ),
    |∑ n ∈ integerInterval a L, squareCharacter p (P.eval n)*squareCharacter q (P.eval n)| ≤
      A*((L:ℝ)/Real.sqrt (p*q)+2*Real.sqrt (p*q)*(1+Real.log (p*q)))

/-- A single constant handles all integer polynomials with the recorded
good reductions, both prime frequencies and the full translated interval. -/
theorem good_integer_quartic_correlation : GoodIntegerQuarticCorrelation := by
  intro hE
  obtain ⟨B,hB,H⟩ := hE
  refine ⟨(B+4)*(B+4),by positivity,?_⟩
  intro P p q _ _ hp hq hcop hgp hgq a L
  let f (s : ℕ) [Fact s.Prime] (t : ZMod s) : ℂ :=
    quadraticChar (ZMod s) ((P.map (Int.castRingHom (ZMod s))).eval t)
  have h := bounded_crt_interval p q hcop (f p) (f q) (B+4) (by positivity)
    (reduced_dft p P hgp B hB.le (H p hp)) (reduced_dft q P hgq B hB.le (H q hq)) a L
  have hv (s : ℕ) [Fact s.Prime] (n : ℤ) : f s (n:ZMod s) = ((squareCharacter s (P.eval n) : ℝ) : ℂ) := by
    simp only [f,squareCharacter,dif_pos (Fact.out : s.Prime),legendreSym]
    have ev := Polynomial.eval_map_apply (p := P) (f := Int.castRingHom (ZMod s)) n
    simp only [Int.coe_castRingHom] at ev
    rw [ev,Complex.ofReal_intCast]
  simp_rw [hv,← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

end
end E365M1
