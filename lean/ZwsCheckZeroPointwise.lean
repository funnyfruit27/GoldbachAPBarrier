import ZwsCheckZeroMoment
import ZwsCheckZeroKernel

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem divisor_block (hn : 1 ≤ n) (R : ℕ) :
    ∑ q ∈ range R, (q:ℝ)^(1/8:ℝ) * |singularTermBinary q n| ≤
      (n.divisors.card:ℝ) * cap := by
  let f : ℕ → ℕ × ℕ := fun q => (n.gcd q, q/(n.gcd q))
  let h : ℕ × ℕ → ℝ := fun z => 16 * decay z.2
  have he (q : ℕ) : (f q).1 * (f q).2 = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right n q)
  have hi : Function.Injective f := by
    intro p q hh
    exact (he p).symm.trans (by rw [hh,he])
  have hs : (range R).image f ⊆ n.divisors ×ˢ range R := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n q,by omega⟩,
      mem_range.mpr ((Nat.div_le_self _ _).trans_lt (mem_range.mp hq))⟩
  calc
    _ ≤ ∑ q ∈ range R, h (f q) := sum_le_sum fun q _ => point_bound hn q
    _ = ∑ z ∈ (range R).image f, h z := (sum_image hi.injOn).symm
    _ ≤ ∑ z ∈ n.divisors ×ˢ range R, h z :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => mul_nonneg (by norm_num) (decay_nn _))
    _ ≤ _ := by
      rw [sum_product]
      simp only [h,← mul_sum,sum_const,nsmul_eq_mul,cap]
      rw [mul_left_comm (16:ℝ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (decay_sum.sum_le_tsum (range R) fun _ _ => decay_nn _) (by norm_num : (0:ℝ) ≤ 16)) (Nat.cast_nonneg n.divisors.card)

theorem moment_uniform (hn : 1 ≤ n) :
    binarySeriesMoment n ≤ (n.divisors.card:ℝ) * cap := by
  have hh := (summable_binarySeriesMoment hn).hasSum.tendsto_sum_nat
  exact le_of_tendsto hh (Eventually.of_forall (divisor_block hn))

theorem binary_mass_eq (m Q : ℕ) :
    combine Q (primeClean m) = ∑ q ∈ range (Q+1), singularTermBinary q m := by
  have hs : range (Q+1) = insert 0 (Icc 1 Q) := by
    ext q
    simp only [mem_range,mem_insert,mem_Icc]; omega
  rw [hs,sum_insert (by simp),singularTermBinary_zero,zero_add]
  exact sum_congr rfl fun q _ => binaryTerm_eq m q

theorem binary_remainder (hn : 1 ≤ n) (Q : ℕ) :
    (Q:ℝ)^(1/8:ℝ) * |combine Q (primeClean n) - goldbachBinarySingularSeries n| ≤
      (n.divisors.card:ℝ) * cap := by
  have hf := summable_singularTermBinary hn
  let S := range (Q+1)
  let f := fun q : ℕ => singularTermBinary q n
  let v := fun q : ℕ => (S:Set ℕ).indicator f q
  have hv : Summable v := hf.indicator _
  have hv' : ∑' q, v q = combine Q (primeClean n) := by
    rw [binary_mass_eq]
    exact (tsum_eq_sum (s:=S) (f:=v) (fun q h => Set.indicator_of_notMem h f)).trans
      (sum_congr rfl (fun q h => Set.indicator_of_mem h f))
  rw [← hv',goldbachBinarySingularSeries,← hv.tsum_sub hf]
  have hle (q : ℕ) : (Q:ℝ)^(1/8:ℝ) * |v q - f q| ≤ (q:ℝ)^(1/8:ℝ) * |f q| := by
    by_cases hq : q ∈ S
    · rw [show v q = f q from Set.indicator_of_mem hq f,sub_self,abs_zero,mul_zero]
      positivity
    have h : Q ≤ q := by unfold S at hq; simp only [mem_range] at hq; omega
    rw [show v q = 0 from Set.indicator_of_notMem hq f,zero_sub,abs_neg]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr h) (by norm_num)) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hv.sub hf).norm)
    (by positivity : 0 ≤ (Q:ℝ)^(1/8:ℝ))).trans ?_
  rw [← tsum_mul_left]
  exact (((hv.sub hf).norm.mul_left _).tsum_le_tsum
    hle (summable_binarySeriesMoment hn)).trans (moment_uniform hn)

#print axioms moment_uniform
#print axioms binary_remainder

end ZwsAudit.Zero
end
