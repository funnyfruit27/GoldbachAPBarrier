import ZwsCheckPrimeMarkLatticeDrop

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

lemma over_total (hn : 4096 ≤ n) (hz : 1 ≤ tunedCut n) (hu : tunedCut n ≤ n)
    (ht : 0 ≤ T) (hb : T^7 ≤ tunedCut n) :
    ∑ p ∈ centralZone n, gateOver n p T ≤ 4 * n * envelope n ^ 128 := by
  have hs : centralZone n ⊆ Ioo 0 n := fun p hp =>
    mem_Ioo.mpr ⟨(zone_info hn hp).1,(zone_info hn hp).2.1⟩
  have hc := pair_moment (by omega : 1 ≤ n) hs 7
  have hv : ((droppedZone n).card:ℝ) * T^7 ≤ 2 * n := by
    have hh := mul_le_mul (dropped_count hn hz hu) hb (by positivity)
      (by positivity : (0:ℝ) ≤ 2 * ((n:ℝ)/tunedCut n))
    exact hh.trans_eq (by field_simp)
  have hf : (centralZone n).filter (fun p => p ∈ droppedZone n) = droppedZone n := by
    ext p
    rw [mem_filter,and_iff_right_of_imp (fun h => dropped_sub n h)]
  unfold gateOver
  rw [sum_add_distrib,← sum_filter,hf,sum_const,nsmul_eq_mul]
  have hw := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) n)
    (show 1 ≤ envelope n ^ 128 from one_le_pow₀ (env_one n))
  change _ ≤ 2 * (n * envelope n ^ 128) at hc
  linarith only [hc,hv,hw]

lemma charged_error (hn : 4096 ≤ n) (hz : 1 ≤ tunedCut n) (hu : tunedCut n ≤ n)
    (hc : logPrices n) (ht : 0 ≤ T) (hv : T ≤ (2:ℝ)^sweepDepth n) (hb : T^7 ≤ tunedCut n)
    (hd : D ∈ Icc 1 (8*standard n)) (hh : H ∈ Icc 1 (8*standard n)) :
    T * |gateBill n D H - duoBill n D H| ≤
      256 * n * log n ^ 18 * envelope n ^ 128 := by
  rw [gate_difference hn (mem_Icc.mp hd).2 (mem_Icc.mp hh).2]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) ht).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun p hp => over_point hn hz hc hd hh hp ht hv).trans ?_
  rw [← mul_sum]
  have h0 := sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=centralZone n) (t:=twinSet n))
    (f:=fun p => gateOver n p T) (fun _ _ _ => over_nn _ _ ht)
  exact (mul_le_mul_of_nonneg_left ((h0.trans (over_total hn hz hu ht hb)))
    (by positivity : 0 ≤ 64*log n^18)).trans_eq (by ring)

#print axioms over_total
#print axioms charged_error

end ZwsAudit.PrimeMark
end
