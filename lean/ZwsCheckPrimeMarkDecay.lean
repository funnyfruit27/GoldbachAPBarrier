import ZwsCheckPrimeMarkSpike
import ZwsCheckPrimeMarkSmall

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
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

theorem low_fee (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      ∀ U : Finset ℕ, (∀ p ∈ U, Twins.both n (cut n (roughLevel l)) p) →
      edgeAt n (ceilingAt n (firstLevel l)) U ≤ ε * capacityAt n := by
  obtain ⟨C,hc,h⟩ := flexible
  filter_upwards [eventually_ge_atTop 3,Crown.rate_small (C * 2^20 * 640^2) he]
    with l hl hl1
  have hk : 6 ≤ firstLevel l := by unfold firstLevel;omega
  have hi : 6 ≤ roughLevel l := by unfold roughLevel;omega
  filter_upwards [h _ hi,edge_price hk,cut_ge_nat (firstLevel l) 4,eventually_ge_atTop 2]
    with n hv hp hz hn ev U hu
  have hd := (scale_safe hk hz).1
  have hs := capacity_nonneg hn ev
  have hm : CapAt n (roughLevel l) C := hv ev
  refine (volume (U:=U.filter (beyond (ceilingAt n (firstLevel l)))) hm ((cut_dec n hi).trans hd)
    (fun p h1 => hu p (mem_filter.mp h1).1) (fun p h1 r hr hx =>
      hd.trans_lt ((mem_filter.mp h1).2 r hr hx))).trans ?_
  have hx : 0 ≤ price (ceilingAt n (firstLevel l)) (standard n) :=
    sum_nonneg fun _ _ => by positivity
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hp 2)
    (by positivity : 0 ≤ C * 2^roughLevel l * capacityAt n)).trans ?_
  have hh : Crown.unitRate (l*2) ≤ Crown.unitRate l := by
    unfold Crown.unitRate
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega))
  have ht := (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C*2^20*640^2)).trans hl1.le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ht hs)
  unfold roughLevel firstLevel Crown.unitRate
  rw [pow_add,mul_comm 8 l,mul_comm 5 l,pow_mul,pow_mul,pow_mul]
  field_simp


theorem slope_decay (K : ℝ) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, K * (firstLevel l + 1 : ℝ) / 2^l < ε := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ) < 2)
  have ht := ((h1.const_mul 5).add h0).const_mul K
  simp only [pow_zero,pow_one,mul_zero,add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he)] with l hl
  simp only [firstLevel,Nat.cast_mul,Nat.cast_ofNat]
  exact lt_of_eq_of_lt (by ring) hl

theorem peak_fee (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      ∀ U : Finset ℕ, (∀ p ∈ U, Twins.both n (cut n (roughLevel l)) p) →
      ∑ p ∈ U, spike n (highAt n l) (cut n (firstLevel l)) p * log n ^ 2 ≤
        ε * capacityAt n := by
  obtain ⟨C,hc,h⟩ := cofactor_bound
  obtain ⟨K,_,hv⟩ := linked
  filter_upwards [slope_decay (C*2^20*K) he,eventually_ge_atTop 2] with l hl hl0
  have hi : 6 ≤ roughLevel l := by unfold roughLevel;omega
  have hk : 6 ≤ lateLevel l := by unfold lateLevel;omega
  have hku : firstLevel l ≤ roughLevel l := by unfold firstLevel roughLevel;omega
  filter_upwards [h _ hi,hv _ (firstLevel l) hk,eventually_ge_atTop 2] with n hh hb hn ev U hu
  have hs := capacity_nonneg hn ev
  have h0 : CofactorCap n (roughLevel l) C := hh ev
  refine (spike_volume hn ev hi hc h0 (cut_dec n hku) hu _).trans ?_
  refine (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ C*2^roughLevel l*capacityAt n)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hl.le hs)
  unfold roughLevel lateLevel firstLevel
  rw [pow_add,mul_comm 8 l,mul_comm 5 l,mul_comm 7 l,pow_mul,pow_mul,pow_mul]
  field_simp

#print axioms low_fee
#print axioms slope_decay
#print axioms peak_fee

end ZwsAudit.PrimeMark
end
