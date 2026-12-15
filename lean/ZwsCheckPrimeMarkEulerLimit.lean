import ZwsCheckPrimeMarkLocalLaw

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma twinHead_tends : Tendsto twinHead atTop (𝓝 (∏' p : ℕ, twin p)) := by
  have ht := twin_converges.hasProd.tendsto_prod_nat.comp
    (tendsto_atTop_mono (f:=fun z : ℕ => z) (g:=fun z => z+1)
      (fun z => Nat.le_succ z) tendsto_id)
  refine ht.congr' (Eventually.of_forall fun z => ?_)
  have hs : head (z:ℝ) ⊆ range (z+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le (α:=ℝ) |>.mp
      ((mem_head (Nat.cast_nonneg _)).mp hp).1))
  symm
  refine prod_subset hs ?_
  intro p hp he
  have hv : ¬ Nat.Prime p := fun h => he ((mem_head (Nat.cast_nonneg _)).mpr
    ⟨Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hp)),h⟩)
  simp [twin,hv]

lemma corrFar_control (hn : 1 ≤ n) (hz : 4 ≤ z) :
    1 ≤ corrFar n z ∧ corrFar n z ≤ exp (2*log n/z) := by
  let S := (Sieve.factors n).filter (fun q => z < q)
  have hp (p) (h : p ∈ S) := (corr_spec (mem_filter.mp h).1).2.2.2
  have hs : S ⊆ n.primeFactors := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  refine ⟨Finset.one_le_prod₀ (fun _ h => hp _ h),?_⟩
  have hx : 0 < (z:ℝ) := by exact_mod_cast (by omega : 0 < z)
  calc
    _ ≤ ∏ p ∈ S, exp (2*log p/z) := by
      refine prod_le_prod₀ (fun p h => zero_le_one.trans (hp p h)) fun p h => ?_
      have hv : (4:ℝ) < p := by exact_mod_cast hz.trans_lt (mem_filter.mp h).2
      have h1 : 1 ≤ log p := by
        rw [Real.le_log_iff_exp_le (by linarith : (0:ℝ)<p)]
        linarith [Real.exp_one_lt_d9]
      have h2 : (0:ℝ) < p-2 := by linarith
      have h3 : (z:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp h).2.le
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [show corr p = 1/(p-2:ℝ)+1 by unfold corr;field_simp;ring]
      exact add_le_add_left ((div_le_div_iff₀ h2 hx).mpr
        (by linarith only [h3,hv,mul_le_mul_of_nonneg_right h1 h2.le])) _
    _ ≤ _ := by
      rw [← Real.exp_sum,← sum_div,← mul_sum,Real.exp_le_exp]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (log_dvd hn hs) (by norm_num)) hx.le

lemma corrFar_tends (i : ℕ) :
    Tendsto (fun n => corrFar n (cut n i)) atTop (𝓝 1) := by
  have hs : Tendsto (fun n : ℕ => 2*log n/(cut n i:ℝ)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [cut_ge_nat i 1,cut_large i 1 (4/ε),
      logNatTop.eventually (eventually_gt_atTop 0)] with n hz hu hl
    rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ he] at hu
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),
      div_lt_iff₀ (by exact_mod_cast hz : (0:ℝ)<cut n i)]
    linarith only [hu,hl]
  have ht := hs.rexp
  rw [Real.exp_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [cut_ge_nat i 4,eventually_ge_atTop 1] with n hz hn
    exact (corrFar_control hn hz).1
  filter_upwards [cut_ge_nat i 4,eventually_ge_atTop 1] with n hz hn
  exact (corrFar_control hn hz).2

#print axioms twinHead_tends
#print axioms corrFar_control
#print axioms corrFar_tends

end ZwsAudit.PrimeMark
end
