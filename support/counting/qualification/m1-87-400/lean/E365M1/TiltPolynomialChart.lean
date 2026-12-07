import E365M1.CuspJetTransport
import E365M1.UniformReducedChart

/-! The polynomial family for the same integer tilt as the finite jet
certificates. Its sections are analytic in the normal coordinate, and a
nonzero seed restriction produces the repeated-root chart or an empty
neighborhood. -/
namespace E365M1
open Polynomial Metric Set P0365Subquarter
open scoped BigOperators NNReal
noncomputable section

def tiltedSourceSection {r q : ℕ} (k i j : ℕ) (p : TiltParameters r q) (z : ℂ) : Polynomial ℂ :=
  (X+C (p.2 : ℂ))^(2*i) * ((X+C (p.2 : ℂ))^3+(C z+C (-(k : ℂ))*X^6))^j

def tiltedSourceFamily {r q : ℕ} (k : ℕ) (p : TiltParameters r q) (z : ℂ) : Polynomial ℂ :=
  ∑ t : Fin ((r+1)*(q+1)), C (p.1 (finProdFinEquiv.symm t)) *
    tiltedSourceSection k (t.val/(q+1)) (t.val%(q+1)) p z

private def RegularCoefficients {Ω : Type*} [TopologicalSpace Ω] (f : Ω → ℂ → Polynomial ℂ) : Prop :=
  (∀ n, Continuous fun p : Ω × ℂ => (f p.1 p.2).coeff n) ∧
  ∀ p n z, AnalyticAt ℂ (fun w => (f p w).coeff n) z

private theorem regular_const {Ω : Type*} [TopologicalSpace Ω] (P : Polynomial ℂ) :
    RegularCoefficients (fun (_ : Ω) (_ : ℂ) => P) := by
  exact ⟨fun _ => continuous_const, fun _ _ _ => analyticAt_const⟩

private theorem regular_C {Ω : Type*} [TopologicalSpace Ω] (f : Ω → ℂ → ℂ)
    (hc : Continuous (fun p : Ω × ℂ => f p.1 p.2)) (ha : ∀ p z, AnalyticAt ℂ (f p) z) :
    RegularCoefficients (fun p z => C (f p z)) := by
  constructor
  · intro n
    by_cases hn : n = 0
    · subst n
      simpa only [coeff_C_zero] using hc
    · simp only [coeff_C, if_neg hn]
      exact continuous_const
  · intro p n z
    by_cases hn : n = 0
    · simpa [hn] using ha p z
    · simp only [coeff_C, if_neg hn]
      exact analyticAt_const

private theorem regular_add {Ω : Type*} [TopologicalSpace Ω] {f g : Ω → ℂ → Polynomial ℂ}
    (hf : RegularCoefficients f) (hg : RegularCoefficients g) :
    RegularCoefficients (fun p z => f p z + g p z) := by
  simp only [RegularCoefficients, coeff_add]
  exact ⟨fun n => (hf.1 n).add (hg.1 n), fun p n z => (hf.2 p n z).add (hg.2 p n z)⟩

private theorem regular_mul {Ω : Type*} [TopologicalSpace Ω] {f g : Ω → ℂ → Polynomial ℂ}
    (hf : RegularCoefficients f) (hg : RegularCoefficients g) :
    RegularCoefficients (fun p z => f p z * g p z) := by
  simp only [RegularCoefficients, coeff_mul]
  exact ⟨fun n => continuous_finsetSum _ (fun t _ => (hf.1 t.1).mul (hg.1 t.2)),
    fun p n z => Finset.analyticAt_fun_sum _ (fun t _ => (hf.2 p t.1 z).mul (hg.2 p t.2 z))⟩

private theorem regular_pow {Ω : Type*} [TopologicalSpace Ω] {f : Ω → ℂ → Polynomial ℂ}
    (hf : RegularCoefficients f) (i : ℕ) : RegularCoefficients (fun p z => (f p z)^i) := by
  induction i with
  | zero => simpa using (regular_const (Ω := Ω) (1 : Polynomial ℂ))
  | succ i ih => simpa only [pow_succ] using regular_mul ih hf

private theorem section_regular {r q : ℕ} (k i j : ℕ) :
    RegularCoefficients (@tiltedSourceSection r q k i j) := by
  have hw : RegularCoefficients (fun (p : TiltParameters r q) (_ : ℂ) => X+C (p.2 : ℂ)) :=
    regular_add (regular_const X) (regular_C (fun (p : TiltParameters r q) (_ : ℂ) => (p.2 : ℂ))
      (by change Continuous (fun t : TiltParameters r q × ℂ => (t.1.2 : ℂ)); fun_prop)
      (fun _ _ => analyticAt_const))
  have hz : RegularCoefficients (fun (_ : TiltParameters r q) (z : ℂ) => C z) :=
    regular_C _ continuous_snd (fun _ _ => analyticAt_id)
  exact regular_mul (regular_pow hw (2*i)) (regular_pow (regular_add (regular_pow hw 3)
    (regular_add hz (regular_const (C (-(k : ℂ))*X^6)))) j)

private theorem family_regular {r q : ℕ} (k : ℕ) : RegularCoefficients (@tiltedSourceFamily r q k) := by
  have hc (t : Fin ((r+1)*(q+1))) : RegularCoefficients (fun (p : TiltParameters r q) (z : ℂ) =>
      C (p.1 (finProdFinEquiv.symm t)) * tiltedSourceSection k (t.val/(q+1)) (t.val%(q+1)) p z) :=
    regular_mul (regular_C (fun (p : TiltParameters r q) (_ : ℂ) => p.1 (finProdFinEquiv.symm t))
      (by change Continuous (fun a : TiltParameters r q × ℂ => a.1.1 (finProdFinEquiv.symm t)); fun_prop)
      (fun _ _ => analyticAt_const)) (section_regular _ _ _)
  simp only [RegularCoefficients, tiltedSourceFamily, finsetSum_coeff]
  exact ⟨fun n => continuous_finsetSum _ (fun t _ => (hc t).1 n),
    fun p n z => Finset.analyticAt_fun_sum _ (fun t _ => (hc t).2 p n z)⟩

private theorem regular_vectors {Ω : Type*} [TopologicalSpace Ω] {f : Ω → ℂ → Polynomial ℂ}
    (hf : RegularCoefficients f) (n : ℕ) :
    Continuous (Function.uncurry (fun p z => coefficients n (f p z))) ∧
      ∀ p z, AnalyticAt ℂ (fun w => coefficients n (f p w)) z := by
  exact ⟨continuous_pi (fun i => hf.1 i.val), fun p z => AnalyticAt.pi (fun i => hf.2 p i.val z)⟩

private theorem tilted_section_degree {r q : ℕ} (k i j : ℕ) (p : TiltParameters r q) (z : ℂ) :
    (tiltedSourceSection k i j p z).natDegree ≤ 2*i+6*j := by
  have hw : (X+C (p.2 : ℂ)).natDegree ≤ 1 := (natDegree_X_add_C _).le
  have ht : ((X+C (p.2 : ℂ))^3+(C z+C (-(k : ℂ))*X^6)).natDegree ≤ 6 := by
    apply (natDegree_add_le_of_le (natDegree_pow_le_of_le 3 hw)
      (natDegree_add_le_of_le (show (C z).natDegree ≤ 0 by simp) (natDegree_C_mul_X_pow_le _ 6))).trans
    norm_num
  exact (natDegree_mul_le_of_le (natDegree_pow_le_of_le (2*i) hw) (natDegree_pow_le_of_le j ht)).trans
    (by omega)

private theorem tilted_family_degree {r q : ℕ} (k : ℕ) (p : TiltParameters r q) (z : ℂ) :
    (tiltedSourceFamily k p z).natDegree ≤ 2*r+6*q := by
  apply natDegree_sum_le_of_forall_le
  intro t _
  apply (natDegree_C_mul_le _ _).trans
  apply (tilted_section_degree _ _ _ _ _).trans
  have hi : t.val/(q+1) < r+1 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr t.isLt
  have hj : t.val%(q+1) < q+1 := Nat.mod_lt t.val (Nat.succ_pos q)
  omega

private theorem at_tilt_seed {r q : ℕ} (k : ℕ) (p : TiltParameters r q) :
    tiltedSourceFamily k p 0 =
      (cuspSeedPolynomial q (fun t : Fin ((r+1)*(q+1)) => p.1 (finProdFinEquiv.symm t)) p.2).eval
        (C (-(k : ℂ))*X^6) := by
  simp only [cuspSeedPolynomial, eval_finsetSum, cuspSeedTerm, eval_mul, eval_C, eval_pow,
    eval_add, eval_X, tiltedSourceFamily, tiltedSourceSection, map_zero, zero_add]
  apply Finset.sum_congr rfl
  intro t _
  rw [add_comm (C (-(k : ℂ))*X^6)]
  ring

/-- Radius and Taylor data apply to the evaluated polynomial section at
every nearby zero of the same tilted curve, including repeated roots. -/
def SourceSectionTaylorChart {r q : ℕ} (p₀ : TiltParameters r q) (k m i j : ℕ) : Prop :=
  ∃ R : ℝ≥0, 0 < R ∧ ∃ B : ℝ, 0 ≤ B ∧ ∃ g : TiltParameters r q → ℂ → Coefficients m,
    ∃ a : closedBall p₀ (R : ℝ) → ℕ → Coefficients m, ∀ p : closedBall p₀ (R : ℝ),
      (∀ n, ‖a p n‖ ≤ B / (R : ℝ)^n) ∧ ∀ z : ℂ, ‖z‖ < (R : ℝ) →
        (∀ d : ℕ, ‖g p z - ∑ n ∈ Finset.range d, z^n • a p n‖ ≤
          B*(‖z‖/(R : ℝ))^d/(1-‖z‖/(R : ℝ))) ∧
        ∀ x : ℂ, ‖x‖ ≤ (R : ℝ) → (tiltedSourceFamily k p.val z).eval x = 0 →
          (coefficientPolynomial m (g p z)).eval x = (tiltedSourceSection k i j p.val z).eval x

def PositiveSeedCharts : Prop :=
  ∀ (r q cutoff : ℕ) (_hs : CertifiedJetShape ((r+1)*(q+1)) q cutoff)
    (p₀ : TiltParameters r q) (_hc : p₀.1 ≠ 0) (_hy : p₀.2 ≠ 0),
    ∃ k : Fin (q+1),
      (∃ R : ℝ, 0 < R ∧ ∀ p z x, dist p p₀ < R → ‖z‖ < R → ‖x‖ < R →
        (tiltedSourceFamily k.val p z).eval x ≠ 0) ∨
      ∃ m : ℕ, 0 < m ∧ m ≤ cutoff ∧ ∀ i j : ℕ, SourceSectionTaylorChart p₀ k.val m i j

/-- A normalized factor or any nonzero limiting coefficient vector at a
positive seed admits one integer tilt. Each actual section on that tilt
has the root and Taylor bounds, or there are no nearby roots. -/
theorem positive_seed_source_charts : PositiveSeedCharts := by
  intro r q cutoff hs p₀ hc hy
  let v := fun t : Fin ((r+1)*(q+1)) => p₀.1 (finProdFinEquiv.symm t)
  have hv : v ≠ 0 := by
    intro hz
    apply hc
    funext a
    simpa only [v, Equiv.symm_apply_apply, Pi.zero_apply] using congrFun hz (finProdFinEquiv a)
  obtain ⟨k,hk⟩ := tilt_at_nondegenerate_seed hs v hv p₀.2 (by exact_mod_cast hy)
  let P := tiltedSourceFamily k.val p₀ 0
  have hP : P ≠ 0 ∧ P.natTrailingDegree ≤ cutoff := by
    simpa only [P, at_tilt_seed, v] using hk
  let D := 2*r+6*q
  obtain ⟨Q,he,hnd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP.1 0
  simp only [map_zero, sub_zero, rootMultiplicity_eq_natTrailingDegree'] at he hnd
  have hQ : Q.eval 0 ≠ 0 := fun hz => hnd (by
    simpa only [map_zero, sub_zero] using (dvd_iff_isRoot.mpr hz : (X-C (0 : ℂ)) ∣ Q))
  have hPd : P.natDegree ≤ D := tilted_family_degree _ _ _
  have hQd : Q.natDegree ≤ D := (natDegree_le_of_dvd (show Q ∣ P from
    ⟨X^P.natTrailingDegree, he.trans (mul_comm _ _)⟩) hP.1).trans hPd
  refine ⟨k, ?_⟩
  by_cases hm : P.natTrailingDegree = 0
  · left
    have he0 : P = Q := by simpa only [hm, pow_zero, one_mul] using he
    have hne : P.eval 0 ≠ 0 := by rw [he0]; exact hQ
    obtain ⟨R,hR,hh⟩ := seed_nonroot_empty_neighborhood (D+1) p₀
      (fun p z => coefficients (D+1) (tiltedSourceFamily k.val p z))
      (regular_vectors (family_regular k.val) (D+1)).1.continuousAt
      (by rw [coefficientPolynomial_coefficients _ _ (by omega : P.natDegree < D+1)]; exact hne)
    refine ⟨R,hR,?_⟩
    intro p z x hp hz hx
    have H := hh p z x hp hz hx
    rwa [coefficientPolynomial_coefficients _ _ (Nat.lt_succ_of_le (tilted_family_degree _ _ _))] at H
  · right
    let m := P.natTrailingDegree
    have hm' : 0 < m := Nat.pos_of_ne_zero hm
    refine ⟨m,hm',hP.2,?_⟩
    intro i j
    let N := 2*i+6*j+1
    have hNF := regular_vectors (family_regular (r := r) (q := q) k.val) (m+D+1)
    have hNS := regular_vectors (section_regular (r := r) (q := q) k.val i j) N
    obtain ⟨R,hR,B,hB,g,a,hh⟩ := local_reduced_taylor_chart m D N hm' Q hQd hQ p₀
      (fun p z => coefficients (m+D+1) (tiltedSourceFamily k.val p z))
      (fun p z => coefficients N (tiltedSourceSection k.val i j p z))
      (congrArg (coefficients (m+D+1)) he) hNF.1 hNS.1 hNF.2 hNS.2
    refine ⟨R,hR,B,hB,g,a,?_⟩
    intro p
    refine ⟨(hh p).1,?_⟩
    intro z hz
    refine ⟨((hh p).2 z hz).1,?_⟩
    intro x hx hroot
    have hd := tilted_family_degree k.val p.val z
    have hdn : (tiltedSourceFamily k.val p.val z).natDegree < m+D+1 := by dsimp [D]; omega
    have h := ((hh p).2 z hz).2 x hx (by
      rw [coefficientPolynomial_coefficients _ _ hdn]
      exact hroot)
    rwa [coefficientPolynomial_coefficients _ _ (Nat.lt_succ_of_le (tilted_section_degree _ _ _ _ _))] at h

end
end E365M1
