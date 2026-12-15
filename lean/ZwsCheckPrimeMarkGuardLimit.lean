import ZwsCheckPrimeMarkGuardFloor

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

lemma log_power_floor (hn : 1 ≤ n) (hb : 0 ≤ β) :
    β*log n - log 2 ≤ log (powerAt n β) := by
  have hk : (1:ℝ) ≤ powerAt n β := by exact_mod_cast power_one hn hb
  have hu : (n:ℝ)^β < (powerAt n β:ℝ)+1 := Nat.lt_floor_add_one _
  have hi := Real.log_le_log (by positivity : (0:ℝ)<(n:ℝ)^β)
    (show (n:ℝ)^β ≤ 2*(powerAt n β:ℝ) by linarith)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow (by positivity)] at hi
  linarith only [hi]

lemma guard_baseline (ha : 0 < α) (β : ℝ) :
    Tendsto (fun n : ℕ => unitFraction (lawMod n α)*(β*log n-log 2-levelPrice))
        atTop (𝓝 (β*lawScale α)) := by
  have hz : Tendsto (fun n : ℕ => unitFraction (lawMod n α)) atTop (𝓝 0) := by
    have hv := (scaled_unit_limit ha).div_atTop logNatTop
    refine hv.congr' ?_
    filter_upwards [logNatTop.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_div_cancel_left₀ _ hn.ne'
  have h1 := ((scaled_unit_limit ha).const_mul β).sub (hz.mul_const (log 2+levelPrice))
  rw [zero_mul,sub_zero] at h1
  exact h1.congr (fun n => by ring)

def guardSave (n : ℕ) (α δ : ℝ) :=
  hitCDF (Nat.primesLE (powerAt n α)) (localMass n) (powerAt n δ) 1

lemma guard_prelimit (ha : 0 < α) (hb : 0 ≤ β) (hc : β < α) (hd : β < δ)
    (ht : 1 ≤ t) :
    ∀ᶠ n : ℕ in atTop, Even n →
      unitFraction (lawMod n α)*(β*log n-log 2-levelPrice) ≤ guardSave n α δ + (t:ℝ)⁻¹ := by
  filter_upwards [power_step hc 1,power_step hd t.factorial,power_ge ha t,
    eventually_ge_atTop 1] with n h1 h2 h3 hn ev
  rw [one_mul] at h1
  have hp := power_one hn hb
  apply le_trans _ (hitCDF_actual ev ht h3 h2)
  apply le_trans _ (basicHit_estimate h1)
  have h0 := fraction_pos (law_pos n α)
  exact mul_le_mul_of_nonneg_left ((sub_le_sub (log_power_floor hn hb) (le_refl levelPrice)).trans
    (level_lower_log hp)) h0.le

theorem guard_save (ha : 0 < α) (hd : 0 < δ) (hw : δ ≤ α) (hc : C < δ*lawScale α) :
    ∀ᶠ n : ℕ in atTop, Even n → C < guardSave n α δ := by
  have hl : 0 < lawScale α := by unfold lawScale; positivity
  obtain ⟨β,hβ,hβ'⟩ := exists_between (max_lt hd ((div_lt_iff₀ hl).2 hc))
  have hb := (max_lt_iff.mp hβ).1
  have h1 := (div_lt_iff₀ hl).mp (max_lt_iff.mp hβ).2
  have hr := sub_pos.mpr h1
  obtain ⟨t,ht⟩ := exists_nat_gt (1/(β*lawScale α-C))
  have ht' : (0:ℝ)<t := lt_trans (by positivity) ht
  have h2 : C + (t:ℝ)⁻¹ < β*lawScale α := by
    rw [div_lt_iff₀ hr] at ht
    have he : 1/(t:ℝ) < β*lawScale α-C := (div_lt_iff₀ ht').mpr (by linarith only [ht])
    rw [one_div] at he
    linarith only [he]
  filter_upwards [(guard_baseline ha β).eventually (lt_mem_nhds h2),
    guard_prelimit ha hb.le (hβ'.trans_le hw) hβ' (Nat.cast_pos.mp ht')] with n h3 h4 ev
  exact lt_of_add_lt_add_right (lt_of_lt_of_le h3 (h4 ev))

#print axioms log_power_floor
#print axioms guard_baseline
#print axioms guard_prelimit
#print axioms guard_save

end ZwsAudit.PrimeMark
end
