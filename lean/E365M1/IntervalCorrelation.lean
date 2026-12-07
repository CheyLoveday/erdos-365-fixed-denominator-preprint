import E365M1.CRTFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The Fourier weights on an actual interval of consecutive integers.
The estimates include the zero frequency and intervals longer than the modulus. -/
namespace E365M1
open scoped BigOperators
noncomputable section

def integerInterval (a : ℤ) (L : ℕ) : Finset ℤ :=
  (Finset.range L).image fun i : ℕ => a+i

def IntegerIntervalIdentification : Prop :=
  ∀ (a : ℤ) (L : ℕ),
    integerInterval a L = Finset.Ico a (a+(L:ℤ))

theorem integerInterval_eq_Ico : IntegerIntervalIdentification := by
  intro a L
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have := Finset.mem_range.mp hi
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  · intro h
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp h
    exact Finset.mem_image.mpr ⟨(x-a).toNat,Finset.mem_range.mpr (by omega),by omega⟩

private theorem char_norm {N : ℕ} [NeZero N] (k : ZMod N) : ‖ZMod.stdAddChar k‖=1 :=
  Circle.norm_coe _

private theorem lower_chord {N : ℕ} [NeZero N] (k : ZMod N) (hk : 2*k.val ≤ N) :
    4*(k.val : ℝ) ≤ N*‖ZMod.stdAddChar k-1‖ := by
  have hN : (0 : ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let θ : ℝ := Real.pi*(k.val : ℝ)/N
  have ht : 0 ≤ θ := by dsimp [θ]; positivity
  have hh : θ ≤ Real.pi/2 := by
    apply (div_le_iff₀ hN).mpr
    have hh' : 2*(k.val : ℝ) ≤ N := by exact_mod_cast hk
    nlinarith only [mul_le_mul_of_nonneg_left hh' Real.pi_pos.le]
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos])
  have hre : (ZMod.stdAddChar k).re = Real.cos (2*θ) := by
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
    rw [← Complex.exp_ofReal_mul_I_re]
    congr 2
    dsimp [θ]
    push_cast
    ring
  have he : ‖ZMod.stdAddChar k-1‖ = 2*Real.sin θ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one (char_norm k),hre,Real.cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq θ]
  have hsin := Real.mul_le_sin ht hh
  have hleft : 2/Real.pi*θ=2*(k.val:ℝ)/N := by dsimp [θ]; field_simp [Real.pi_ne_zero] <;> ring
  rw [hleft] at hsin
  rw [he]
  nlinarith only [(div_le_iff₀ hN).mp hsin]

private theorem char_neg_chord {N : ℕ} [NeZero N] (k : ZMod N) :
    ‖ZMod.stdAddChar (-k)-1‖=‖ZMod.stdAddChar k-1‖ := by
  have he : ZMod.stdAddChar (-k)*ZMod.stdAddChar k=1 := by rw [← AddChar.map_add_eq_mul]; simp
  calc
    _ = ‖(ZMod.stdAddChar (-k)-1)*ZMod.stdAddChar k‖ := by rw [norm_mul,char_norm,mul_one]
    _ = ‖1-ZMod.stdAddChar k‖ := by rw [sub_mul,he,one_mul]
    _ = _ := norm_sub_rev _ _

private theorem interval_chord {N : ℕ} [NeZero N] (a : ℤ) (L : ℕ) (k : ZMod N) :
    ‖∑ n ∈ integerInterval a L, ZMod.stdAddChar (k*(n : ZMod N))‖ *
      ‖ZMod.stdAddChar k-1‖ ≤ 2 := by
  have hf : Function.Injective (fun j : ℕ => a+(j:ℤ)) := by
    intro i j hij
    change a+(i:ℤ)=a+(j:ℤ) at hij
    exact_mod_cast add_left_cancel hij
  have he : (∑ n ∈ integerInterval a L, ZMod.stdAddChar (k*(n:ZMod N))) =
      ZMod.stdAddChar (k*(a:ZMod N))*∑ j ∈ Finset.range L, ZMod.stdAddChar k^j := by
    rw [integerInterval,Finset.sum_image hf.injOn,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Int.cast_add,Int.cast_natCast,mul_add,AddChar.map_add_eq_mul]
    congr 1
    rw [mul_comm,← nsmul_eq_mul,AddChar.map_nsmul_eq_pow]
  rw [he,norm_mul,char_norm,one_mul,←norm_mul,geom_sum_mul]
  calc
    _ ≤ ‖ZMod.stdAddChar k^L‖+‖(1:ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow,char_norm,one_pow,norm_one]; norm_num

private theorem sum_reciprocals (N : ℕ) [NeZero N] :
    (∑ k : ZMod N, ((k.val : ℝ))⁻¹) ≤ 1+Real.log N := by
  classical
  let f : ℕ → ℝ := fun i => (i:ℝ)⁻¹
  have he : (∑ k : ZMod N, f k.val) = ∑ i ∈ (Finset.univ.image (ZMod.val : ZMod N → ℕ)), f i :=
    (Finset.sum_image (ZMod.val_injective N).injOn).symm
  have hsub : (Finset.univ.image (ZMod.val : ZMod N → ℕ)) ⊆ insert 0 (Finset.Icc 1 N) := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    by_cases h : k.val=0
    · simp [h]
    · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega,(ZMod.val_lt k).le⟩)
  change (∑ k : ZMod N, f k.val) ≤ _
  rw [he]
  calc
    _ ≤ ∑ i ∈ insert 0 (Finset.Icc 1 N), f i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [f]; positivity)
    _ = ((harmonic N : ℚ) : ℝ) := by
      rw [Finset.sum_insert (by simp),harmonic_eq_sum_Icc]
      simp [f]
    _ ≤ _ := harmonic_le_one_add_log N

/-- The complete Fourier weight of an integer interval is at most its
length plus two harmonic sums over a full residue system. -/
def IntegerIntervalFourierWeight : Prop :=
  ∀ (N : ℕ) [NeZero N] (a : ℤ) (L : ℕ),
    (∑ k : ZMod N, ‖∑ n ∈ integerInterval a L, ZMod.stdAddChar (k*(n:ZMod N))‖) ≤
      L+2*(N:ℝ)*(1+Real.log N)

theorem integer_interval_fourier_weight : IntegerIntervalFourierWeight := by
  intro N _ a L
  classical
  let W (k : ZMod N) : ℝ := ‖∑ n ∈ integerInterval a L, ZMod.stdAddChar (k*(n:ZMod N))‖
  let f (k : ZMod N) : ℝ := (k.val:ℝ)⁻¹
  have hf (k : ZMod N) : 0 ≤ f k := by dsimp [f]; positivity
  have hN : (0 : ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have bound (k : ZMod N) : W k ≤ (if k=0 then (L:ℝ) else 0) + N*(f k+f (-k)) := by
    by_cases hk : k=0
    · subst k
      have hi : (integerInterval a L).card = L := by
        rw [integerInterval,Finset.card_image_of_injective _ (fun i j h => by omega),Finset.card_range]
      simp [W,f,hi]
    rw [if_neg hk,zero_add]
    have hz : 0<k.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero k).not.mpr hk)
    have hn : (-k).val=N-k.val := by simp [ZMod.neg_val,hk]
    have hnpos : 0<(-k).val := by rw [hn]; exact Nat.sub_pos_of_lt (ZMod.val_lt k)
    have hc := interval_chord a L k
    change W k*‖ZMod.stdAddChar k-1‖ ≤ 2 at hc
    have hw : 0 ≤ W k := norm_nonneg _
    have hi (t : ZMod N) (ht : 0 < t.val) (hch : 4*(t.val:ℝ) ≤ N*‖ZMod.stdAddChar k-1‖) :
        W k ≤ N*f t := by
      change W k ≤ (N:ℝ)*(t.val:ℝ)⁻¹
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (by exact_mod_cast ht)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hch hw, mul_le_mul_of_nonneg_left hc hN.le,hN]
    by_cases half : 2*k.val ≤ N
    · exact (hi k hz (lower_chord k half)).trans
        (mul_le_mul_of_nonneg_left (by linarith [hf (-k)]) hN.le)
    · have half' : 2*(-k).val ≤ N := by rw [hn]; omega
      have ch := lower_chord (-k) half'
      rw [char_neg_chord] at ch
      exact (hi (-k) hnpos ch).trans (mul_le_mul_of_nonneg_left (by linarith [hf k]) hN.le)
  have negsum : (∑ k : ZMod N, f (-k)) = ∑ k, f k :=
    Equiv.sum_comp (Equiv.neg (ZMod N)) f
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => bound k)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum, negsum] at h
  have hsum : (∑ k : ZMod N, if k=0 then (L:ℝ) else 0) = L := by simp
  rw [hsum] at h
  change (∑ k : ZMod N, W k) ≤ _
  apply h.trans
  have hs : (∑ k : ZMod N, f k) ≤ 1+Real.log N := sum_reciprocals N
  nlinarith only [mul_le_mul_of_nonneg_left hs hN.le]

/-- A uniform transform bound on both prime factors controls the original
interval, with the inverse-CRT frequency multipliers retained. -/
theorem bounded_crt_interval (p q : ℕ) [NeZero p] [NeZero q] [NeZero (p*q)]
    (hc : p.Coprime q) (f : ZMod p → ℂ) (g : ZMod q → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ k, ‖ZMod.dft f k‖ ≤ B*Real.sqrt p) (hg : ∀ k, ‖ZMod.dft g k‖ ≤ B*Real.sqrt q)
    (a : ℤ) (L : ℕ) : ‖∑ n ∈ integerInterval a L, f (n:ZMod p)*g (n:ZMod q)‖ ≤
      B*B*((L:ℝ)/Real.sqrt (p*q)+2*Real.sqrt (p*q)*(1+Real.log (p*q))) := by
  let F (z : ZMod (p*q)) := f ((ZMod.chineseRemainder hc z).1)*g ((ZMod.chineseRemainder hc z).2)
  have hp' : (0:ℝ)<p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hq' : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hs : 0 < Real.sqrt ((p:ℝ)*q) := Real.sqrt_pos.2 (mul_pos hp' hq')
  have hsq := Real.sq_sqrt (mul_nonneg hp'.le hq'.le)
  have hDF (k : ZMod (p*q)) : ‖ZMod.dft F k‖ ≤ B*B*Real.sqrt ((p:ℝ)*q) := by
    change ‖ZMod.dft (fun z : ZMod (p*q) => f ((ZMod.chineseRemainder hc z).1)*g ((ZMod.chineseRemainder hc z).2)) k‖ ≤ _
    rw [crt_product_dft, norm_mul, Real.sqrt_mul hp'.le]
    calc
      _ ≤ (B*Real.sqrt p)*(B*Real.sqrt q) := mul_le_mul
        (hf _) (hg _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hb := integer_sum_le_fourier_weight (p*q) (integerInterval a L) F _ hDF
  have he (n : ℤ) : F (n : ZMod (p*q))=f (n:ZMod p)*g (n:ZMod q) := by simp [F]
  simp only [he,Nat.cast_mul] at hb
  have hw := integer_interval_fourier_weight (p*q) a L
  simp only [Nat.cast_mul] at hw
  apply hb.trans
  calc
    _ ≤ (B*B*Real.sqrt ((p:ℝ)*q)/(p*q))*(L+2*((p:ℝ)*q)*(1+Real.log ((p:ℝ)*q))) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by
      have alg (w t z l : ℝ) (hz : z ≠ 0) :
          (w*z/z^2)*(l+2*z^2*t) = w*(l/z+2*z*t) := by
        field_simp [hz]
        <;> ring
      simpa only [hsq] using alg (B*B) (1+Real.log ((p:ℝ)*q)) (Real.sqrt ((p:ℝ)*q)) L hs.ne'


/-- Apply E03 at both twisted CRT frequencies before completing the sum
over all integers of the interval. -/
def GoodQuarticIntervalCorrelation : Prop :=
  ∀ (_hE : SquarefreeQuarticCharacterBound),
    ∃ C : ℝ, 0 < C ∧ ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] [NeZero (p*q)],
      Odd p → Odd q → p.Coprime q → ∀ (J : Polynomial (ZMod p)) (K : Polynomial (ZMod q)),
      Squarefree J → 0 < J.natDegree → J.natDegree ≤ 4 → Squarefree K →
      0 < K.natDegree → K.natDegree ≤ 4 → ∀ a : ℤ, ∀ L : ℕ,
      ‖∑ n ∈ integerInterval a L,
        (quadraticChar (ZMod p) (J.eval (n:ZMod p)) : ℂ) *
        (quadraticChar (ZMod q) (K.eval (n:ZMod q)) : ℂ)‖ ≤
        C*((L:ℝ)/Real.sqrt (p*q)+2*Real.sqrt (p*q)*(1+Real.log (p*q)))

theorem good_quartic_interval_correlation : GoodQuarticIntervalCorrelation := by
  intro hE
  obtain ⟨C,hC,H⟩ := hE
  refine ⟨C*C,mul_pos hC hC,?_⟩
  intro p q _ _ _ hp hq hc J K hJ hj₀ hj₄ hK hk₀ hk₄ a L
  let f (z : ZMod p) : ℂ := quadraticChar (ZMod p) (J.eval z)
  let g (z : ZMod q) : ℂ := quadraticChar (ZMod q) (K.eval z)
  exact bounded_crt_interval p q hc f g C hC.le (H p hp J hJ hj₀ hj₄)
    (H q hq K hK hk₀ hk₄) a L

end
end E365M1
