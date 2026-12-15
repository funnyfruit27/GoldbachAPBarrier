import ZwsCheckPrimeMarkNormBill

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

lemma nonnegative_gain (g : Global) (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      duoBill n D H - duoBase n D H ≤ capacityAt n / 4 + ε * logUnit n A := by
  filter_upwards [duo_rate g ha A he,eventually_ge_atTop 1] with n ht hn ev D hd H hh
  have hp : 0 ≤ n * centralMass n := by
    rw [← total_pair hn,half_character]
    exact sum_nonneg fun _ _ => pair_nn ..
  have hx := (abs_le.mp (ht ev D hd H hh)).1
  unfold trueExcess duoExcess at hx
  linarith only [hp,hx]

lemma lower_ratio_aux {u v y z : ℝ} (hu : 0 < u) (hv : u < v) (hy : 0 ≤ y)
    (hz : v/4 * y < z) {w : ℝ}
    (hw : z-w ≤ y/4 + ((v-u)/(4*(u+1)))*y) :
    (u-1)/4*y < w ∧ (u-1)*z < u*w := by
  have he : 0 ≤ (v-u)/(4*(u+1))*y :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hv.le) (by positivity)) hy
  have hf : (u+1)*((v-u)/(4*(u+1))*y) = (v-u)*y/4 := by field_simp
  have hg := mul_le_mul_of_nonneg_left hw hu.le
  have hx := mul_nonneg hu.le he
  constructor <;> linarith only [he,hf,hg,hw,hx,hz]

theorem base_ratio (g : Global) (ha : α < 1/4) (hc : 0 < C) (hb : (C+1)*α < 1) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      (C^2-1)/4 * capacityAt n < duoBase n D H ∧
      (C^2-1) * duoBill n D H < C^2 * duoBase n D H := by
  obtain ⟨V,h1,h2,h3⟩ := slope_extra hc hb
  have ht : 0 < (V^2-C^2)/(4*(C^2+1)) := div_pos (sub_pos.mpr h2) (by positivity)
  filter_upwards [bill_lower ha (hc.trans h1) h3,
    nonnegative_gain g ha 0 ht,eventually_ge_atTop 2] with n hh hv hn ev D hd H hu
  have hx := hv ev D hd H hu
  rw [logUnit,pow_zero,div_one] at hx
  exact lower_ratio_aux (by positivity) h2 (capacity_nonneg hn ev) (hh ev D hd H hu) hx

theorem nine_quarters (ha : α < 1/4) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      9/4 * capacityAt n < duoBill n D H := by
  simpa only [show (3:ℝ)^2 = 9 by norm_num] using
    bill_lower ha (by norm_num : (0:ℝ) < 3) (by linarith)

theorem eight_ninths (g : Global) (ha : α < 1/4) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      9/4 * capacityAt n < duoBill n D H ∧ 2 * capacityAt n < duoBase n D H ∧
      8 * duoBill n D H < 9 * duoBase n D H := by
  filter_upwards [nine_quarters ha,base_ratio g ha (by norm_num : (0:ℝ)<3) (by linarith)]
    with n hj hg ev D hd H hh
  refine ⟨hj ev D hd H hh,?_⟩
  simpa only [show (3:ℝ)^2 = 9 by norm_num,show (9:ℝ)-1 = 8 by norm_num,
    show (8:ℝ)/4 = 2 by norm_num] using hg ev D hd H hh

#print axioms nonnegative_gain
#print axioms lower_ratio_aux
#print axioms base_ratio
#print axioms nine_quarters
#print axioms eight_ninths

end ZwsAudit.PrimeMark
end
