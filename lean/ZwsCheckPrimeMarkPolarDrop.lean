import ZwsCheckPrimeMarkPolarGate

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

local notation "τ" => Rougher.tau

lemma polar_small (hn : 4096 ≤ n) (hd : D ∈ Icc 1 (8*standard n))
    (hh : H ∈ Icc 1 (8*standard n)) (hp : p ∈ centralZone n \ twinSet n)
    (hv : polarGatePair n D E H F p ≠ 0) (ht : 0 ≤ T) (hu : T ≤ (2:ℝ)^sweepDepth n) :
    T*(τ p^3 * τ (n-p)^3) ≤ gateOver n p T := by
  have hx := tau_nn p
  have hy := tau_nn (n-p)
  unfold gateOver
  rcases le_or_gt T (max (τ p) (τ (n-p))) with h|h
  · exact (seven_large hx hy h).trans (le_add_of_nonneg_right (by split <;> positivity))
  have hm := zone_info hn (mem_sdiff.mp hp).1
  have hl : peak n p ≤ sweepDepth n := by
    by_contra! h1
    exact h.not_ge (hu.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h1.le).trans
      (tau_peak hm.1 hm.2.1)))
  rw [ite_eq_left (polar_missing hn hd hh hp hv hl)]
  exact (seven_short hx hy ht h.le).trans (le_add_of_nonneg_left (by positivity))

lemma polar_point (hn : 4096 ≤ n) (hz : 1 ≤ tunedCut n) (hc : logPrices n)
    (hd : D ∈ Icc 1 (8*standard n)) (hh : H ∈ Icc 1 (8*standard n))
    (he : E ≤ D) (hf : F ≤ H) (hp : p ∈ centralZone n \ twinSet n) (ht : 0 ≤ T) (hu : T ≤ (2:ℝ)^sweepDepth n) :
    T * |polarGatePair n D E H F p| ≤ 64 * log n ^ 18 * gateOver n p T := by
  by_cases hv : polarGatePair n D E H F p = 0
  · rw [hv,abs_zero,mul_zero]
    exact mul_nonneg (by positivity) (over_nn n p ht)
  obtain ⟨h1,h2,_,_,h3,h4⟩ := zone_info hn (mem_sdiff.mp hp).1
  have ha := polar_price hn hz hc h1 h2.le h3 (mem_Icc.mp hd).2 he
  have hb := polar_price hn hz hc (Nat.sub_pos_of_lt h2) (Nat.sub_le ..) h4 (mem_Icc.mp hh).2 hf
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul ha hb (abs_nonneg _)
    ((abs_nonneg _).trans ha)) ht
  rw [polarGatePair,abs_mul]
  refine h5.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (polar_small hn hd hh hp hv ht hu) (by positivity)))
  apply le_of_eq
  ring

lemma polar_charged (hn : 4096 ≤ n) (hz : 1 ≤ tunedCut n) (hu : tunedCut n ≤ n)
    (hc : logPrices n) (ht : 0 ≤ T) (hv : T ≤ (2:ℝ)^sweepDepth n) (hb : T^7 ≤ tunedCut n)
    (hd : D ∈ Icc 1 (8*standard n)) (hh : H ∈ Icc 1 (8*standard n)) (he : E ≤ D) (hf : F ≤ H) :
    T * |polarGateSum n D E H F - polarBill n D E H F| ≤
      256 * n * log n ^ 18 * envelope n ^ 128 := by
  rw [polar_difference]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) ht).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun p hp => polar_point hn hz hc hd hh he hf hp ht hv).trans ?_
  rw [← mul_sum]
  have h0 := sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=centralZone n) (t:=twinSet n))
    (f:=fun p => gateOver n p T) (fun _ _ _ => over_nn _ _ ht)
  exact (mul_le_mul_of_nonneg_left ((h0.trans (over_total hn hz hu ht hb)))
    (by positivity : 0 ≤ 64*log n^18)).trans_eq (by ring)

theorem polar_gate_rate (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ D ∈ Icc 1 (8*standard n), ∀ H ∈ Icc 1 (8*standard n), ∀ E ≤ D, ∀ F ≤ H,
      |polarGateSum n D E H F - polarBill n D E H F| ≤ ε * ((n:ℝ)/log n^A) := by
  filter_upwards [edge_available,eventually_ge_atTop 4096,huge_scale (A+147),
    logNatTop.eventually (eventually_ge_atTop 1),
    logNatTop.eventually (eventually_ge_atTop (256*logScale^128/ε)),test_exists 1 0]
    with n hc hn ht hl hv hs D hd H hh E hee F hff
  have h1 : 0 < log n := by linarith
  have hz : 1 ≤ tunedCut n := (Nat.one_le_pow _ _ (by decide : 1 ≤ 2)).trans hs.2.2
  have hu : tunedCut n ≤ n := cut_below n _
  exact le_of_mul_le_mul_left ((polar_charged hn hz hu hc (by positivity) ht.1 ht.2 hd hh hee hff).trans
    (gate_clearance he hl hv A)) (by positivity : 0 < log n^(A+147))

#print axioms polar_small
#print axioms polar_point
#print axioms polar_charged
#print axioms polar_gate_rate

end ZwsAudit.PrimeMark
end
