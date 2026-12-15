import ZwsCheckPrimeMarkLatticeLocal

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

lemma lattice_cut_below (k : ℕ) : ∀ᶠ n : ℕ in atTop, gateCut n ≤ cut n k := by
  filter_upwards [test_exists k 0] with n h
  have hz : 1 ≤ tunedCut n := (Nat.one_le_pow _ _ (by decide : 1 ≤ 2)).trans h.2.2
  have hv : gateCut n ^ (2^k) ≤ n := by
    rw [gateCut,← pow_mul]
    exact (Nat.pow_le_pow_right hz ((Nat.mul_le_mul_right _
      (Nat.le_add_right (sweepDepth n) 4)).trans h.2.1)).trans (Twins.brackets n _).1
  by_contra! hh
  exact (Twins.brackets n k).2.not_ge ((Nat.pow_le_pow_left (Nat.succ_le_of_lt hh) _).trans hv)

lemma volume_bound (ha : α < 1/4) :
    ∃ θ : ℝ, θ < 1/2 ∧ ∀ᶠ n : ℕ in atTop, ∀ D, D ≤ powerAt n α →
      ((latticeBox n D).card:ℝ) ≤ (n:ℝ)^θ := by
  obtain ⟨β,hb,hr⟩ := product_window ha
  obtain ⟨θ,hv,hw⟩ := exists_between hb
  obtain ⟨k,hk⟩ := (exp_gain (sub_pos.mpr hv) ((1:ℕ):ℝ)).exists
  refine ⟨θ,hw,?_⟩
  filter_upwards [hr,lattice_cut_below k,eventually_ge_atTop 1] with n hh he hn D hd
  have hc := shrink_power hn hk
  rw [pow_one] at hc
  refine le_trans ?_ hc
  rw [← Nat.cast_mul]
  refine Nat.cast_le.mpr ?_
  rw [latticeBox,card_product,card_product,Nat.card_Ioc,Nat.card_Icc,Nat.card_Icc,
    Nat.add_sub_cancel,Nat.add_sub_cancel,← mul_assoc,mul_comm _ D]
  exact Nat.mul_le_mul ((Nat.mul_le_mul hd (Nat.sub_le ..)).trans hh) he

lemma lattice_count (hn : 4096 ≤ n) (hz : 1 ≤ tunedCut n) (hc : logPrices n)
    (hd : D ≤ 8*standard n) (hh : H ≤ 8*standard n) :
    |gateBill n D H - congrMain n D H| ≤
      (latticeBox n D).card * ((latticeBox n H).card * (648 * log n ^ 18)) := by
  rw [congr_expansion hn hz hd hh,congrMain,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z h1 => ?_)
  rw [← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ h2 => congr_local hn hc hd hh h1 h2)

lemma volume_pay (ht : θ < 1/2) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^θ * ((n:ℝ)^θ * (648 * log n ^ 18)) ≤ ε * ((n:ℝ)/log n^A) := by
  filter_upwards [logs_small (A+18) (648/ε) (show 0 < 1-(θ+θ) by linarith),
    logNatTop.eventually (eventually_gt_atTop 0),eventually_ge_atTop 1] with n hh hl hn
  have hn' : 0 < (n:ℝ) := by positivity
  rw [pow_add,div_mul_eq_mul_div,div_le_iff₀ he] at hh
  have hm := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n:ℝ)^(θ+θ))
  rw [← mul_assoc _ _ ε,← Real.rpow_add hn',show θ+θ+(1-(θ+θ)) = 1 by ring,Real.rpow_one] at hm
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < log n ^ A),← mul_assoc,← Real.rpow_add hn']
  linarith only [hm]

#print axioms lattice_cut_below
#print axioms volume_bound
#print axioms lattice_count
#print axioms volume_pay

end ZwsAudit.PrimeMark
end
