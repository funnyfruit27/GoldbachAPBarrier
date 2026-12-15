import ZwsCheckPrimeMarkNormSign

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

lemma zone_density (n : ℕ) : (n:ℝ) ≤ 4 * ((centralZone n).card:ℝ) + 4 := by
  suffices n ≤ 4 * (centralZone n).card + 4 by exact_mod_cast this
  rw [centralZone,Nat.card_Ioc,Coupled.start,Coupled.stop]
  omega

lemma slope_extra (hc : 0 < C) (hb : (C+1)*α < 1) :
    ∃ V : ℝ, C < V ∧ C^2 < V^2 ∧ (V+1)*α < 1 := by
  obtain ⟨B,h1,h2⟩ := raise_slope hb
  have h3 : C < B-1 := by linarith
  refine ⟨B-1,h3,pow_lt_pow_left₀ h3 hc.le (by decide),?_⟩
  rwa [sub_add_cancel]

lemma zone_price (hb : C^2 < Z^2) : ∀ᶠ n : ℕ in atTop,
    C^2 / 4 * n < ((centralZone n).card:ℝ) * Z^2 := by
  have hh : 0 < Z^2-C^2 := sub_pos.mpr hb
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (4*Z^2/(Z^2-C^2)))] with n hn
  have ht := (div_lt_iff₀ hh).mp hn
  linarith only [ht,mul_le_mul_of_nonneg_right (zone_density n) (sq_nonneg Z)]

theorem separated_lower (ha : α < 1/4) (hc : 0 < C) (hb : (C+1)*α < 1) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      C^2 / 4 * capacityAt n < separatedMain n D H := by
  obtain ⟨V,h1,h2,h3⟩ := slope_extra hc hb
  filter_upwards [zone_price h2,mean_product ha (hc.trans h1) h3,eventually_ge_atTop 2]
    with n ht hv hn ev D hd H hh
  rw [separatedMain,capacityAt,mul_left_comm]
  refine mul_lt_mul_of_pos_left (ht.trans_le ?_) (zero_lt_one.trans_le (sigma_ge hn ev))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (hv D hd H hh)

lemma separated_cost (ha : α < 1/4) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      |duoBill n D H - separatedMain n D H| ≤ ε * capacityAt n := by
  filter_upwards [separated_bill ha 0 he,eventually_ge_atTop 2] with n hh hn ev D hd H ht
  have hv := (hh ev D hd H ht).trans
    (mul_le_mul_of_nonneg_left (pay_log hn ev 0) he.le)
  simpa only [logUnit,pow_zero,div_one] using hv

theorem bill_lower (ha : α < 1/4) (hc : 0 < C) (hb : (C+1)*α < 1) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      C^2 / 4 * capacityAt n < duoBill n D H := by
  obtain ⟨V,h1,h2,h3⟩ := slope_extra hc hb
  filter_upwards [separated_lower ha (hc.trans h1) h3,
    separated_cost ha (show 0 < (V^2-C^2)/4 by linarith only [h2])] with n hh hv ev D hd H ht
  linarith only [hh ev D hd H ht,(abs_le.mp (hv ev D hd H ht)).1]

#print axioms zone_density
#print axioms slope_extra
#print axioms zone_price
#print axioms separated_lower
#print axioms separated_cost
#print axioms bill_lower

end ZwsAudit.PrimeMark
end
