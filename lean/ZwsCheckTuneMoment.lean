import ZwsCheckTuneDecay

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Tune
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def ceiling (C δ : ℝ) := C^2 * ∑' k, fall δ k

lemma ceiling_nn (C δ : ℝ) : 0 ≤ ceiling C δ :=
  mul_nonneg (sq_nonneg _) (tsum_nonneg (fall_nn _))

theorem shell_moment (hc : DivBound C δ) (hn : 1 ≤ n) (R : ℕ) :
    ∑ q ∈ range R, (q:ℝ)^(1-3*δ:ℝ) * |singularTermBinary q n| ≤
      (n.divisors.card:ℝ) * ceiling C δ := by
  let f : ℕ → ℕ × ℕ := fun q => (n.gcd q, q/(n.gcd q))
  let h : ℕ × ℕ → ℝ := fun z => C^2 * fall δ z.2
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
    _ ≤ ∑ q ∈ range R, h (f q) := sum_le_sum fun q _ => point_whole hc hn q
    _ = ∑ z ∈ (range R).image f, h z := (sum_image hi.injOn).symm
    _ ≤ ∑ z ∈ n.divisors ×ˢ range R, h z :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => mul_nonneg (by positivity) (fall_nn δ _))
    _ ≤ _ := by
      rw [sum_product]
      simp only [h,← mul_sum,sum_const,nsmul_eq_mul,ceiling]
      rw [mul_left_comm (C^2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((fall_sum hc.pos).sum_le_tsum (range R) fun _ _ => fall_nn δ _) (sq_nonneg C)) (Nat.cast_nonneg n.divisors.card)

theorem moment_tail (hc : DivBound C δ) (hn : 1 ≤ n) (Q : ℕ) :
    (Q:ℝ)^(1-3*δ:ℝ) * |combine Q (primeClean n) - goldbachBinarySingularSeries n| ≤
      (n.divisors.card:ℝ) * ceiling C δ := by
  have hs : Summable (fun q : ℕ => (q:ℝ)^(1-3*δ:ℝ) * |singularTermBinary q n|) :=
    summable_of_sum_range_le (fun _ => by positivity) (shell_moment hc hn)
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
  have hle (q : ℕ) : (Q:ℝ)^(1-3*δ:ℝ) * |v q - f q| ≤ (q:ℝ)^(1-3*δ:ℝ) * |f q| := by
    by_cases hq : q ∈ S
    · rw [show v q = f q from Set.indicator_of_mem hq f,sub_self,abs_zero,mul_zero]
      positivity
    have h : Q ≤ q := by unfold S at hq; simp only [mem_range] at hq; omega
    rw [show v q = 0 from Set.indicator_of_notMem hq f,zero_sub,abs_neg]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr h) (sub_nonneg.mpr hc.low)) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hv.sub hf).norm)
    (by positivity : 0 ≤ (Q:ℝ)^(1-3*δ:ℝ))).trans ?_
  rw [← tsum_mul_left]
  exact (((hv.sub hf).norm.mul_left _).tsum_le_tsum
    hle hs).trans (hs.tsum_le_of_sum_range_le (shell_moment hc hn))

#print axioms shell_moment
#print axioms moment_tail

end ZwsAudit.Tune
end
