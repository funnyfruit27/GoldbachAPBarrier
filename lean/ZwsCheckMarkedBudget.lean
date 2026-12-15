import ZwsCheckMarkedJoint

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open ZwsAudit.Rougher
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma joint_budget (h : Ready n Q C T) :
    jointCost n Q ≤ screenFee n Q C := by
  have ht : 0 ≤ 2 * log n := by have := log_nn n;positivity
  have hh : 0 ≤ C * apErr n := by have := h.ap.1;unfold apErr;positivity
  have h1 : toll n * testCost n Q ≤ testCharge n Q C := le_add_of_nonneg_right hh
  exact (mul_le_mul_of_nonneg_right h1 ht).trans
    (le_mul_of_one_le_left (mul_nonneg (test_nn h) ht) (by exact_mod_cast h.startQ))

lemma bill_ap (_h : Ready n Q C T) (a b : ℕ) :
    APfee n a b Q C T ≤ bill n a b Q C T := by
  unfold APfee bill
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

theorem summed (h : Ready n Q C T) (hw : Piece n a b) (he : 1 < e)
    (hu : e ≤ Q) (hm : e*(8*Q) ≤ reverseCut n b) (hc : costs n e Q T) :
    |bothAt n a b Q e 1| ≤ fee n * bill n a b Q C T := by
  have ht := zero_le_one.trans (toll_one n)
  have ha := flip_prime h hw he.le hm hc
  have h1 := (raw_bound h (hw.frame h.big h.high) he (by decide : 1 ≤ (1:ℕ))
    (by simpa using hu)).trans (joint_budget h)
  have h2 := ha.trans (mul_le_mul_of_nonneg_left (bill_ap h a b) ht)
  rw [single_eq h hw he hu]
  exact (abs_sub ..).trans ((add_le_add h1 h2).trans ((add_comm ..).le.trans (payment h _ _)))

theorem set_mark (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ Q, permitted n Q →
    ∃ C T, Ready n Q C T ∧ (∀ e ∈ Icc 2 Q, costs n e Q T) ∧
      ∀ a b, fee n * bill n a b Q C T ≤ Tune.loss n Q a b ε := by
  obtain ⟨C,hC,h⟩ := aprime g
  have he' : 0 < ε/2 := by positivity
  obtain ⟨V,hV,hv⟩ := series_bound he'
  obtain ⟨W,hW,hw⟩ := attached_bound he'
  let Z := max V W
  have hZ : 0 < Z := lt_of_lt_of_le hV (le_max_left ..)
  filter_upwards [eventually_ge_atTop 72,logNatTop.eventually (eventually_ge_atTop 8),
    env_small 6 (by positivity : (0:ℝ) ≤ 2500*(8*C+16)) he,
    env_small 2 (by positivity : (0:ℝ) ≤ 2500*Z) he'] with n hn hl ha hb ev Q hq
  have h0 := hq.1
  have hf := (full n).frame hn hl
  have hq' : 8*Q ≤ start n := by exact_mod_cast hq.2.trans hf.root
  have hxn := hq'.trans (hf.sorted.trans hf.ab.2.2)
  have small (y R : ℝ) (h1 : R ≤ Z) {X : ℕ} (hx : Q ≤ X)
      (h2 : |y| * X ≤ R * (n:ℝ)^(ε/2:ℝ)) :
      |y| ≤ Z * (n:ℝ)^(ε/2:ℝ) / Q :=
    (le_div_iff₀ (by positivity : (0:ℝ)<Q)).mpr
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) (abs_nonneg _)).trans
       (h2.trans (mul_le_mul_of_nonneg_right h1 (by positivity))))
  refine ⟨C,Z * (n:ℝ)^(ε/2:ℝ)/Q,⟨hn,hl,h0,hq.2,⟨hC,h⟩,by positivity,?_⟩,?_,
    reduce_bill hC hZ hq.2 ha hb⟩
  · exact fun X hx hu => small _ V (le_max_left ..) hx
      (hv (by omega) ev (h0.trans hx) (hu.trans hxn))
  intro e hge
  have hh := mem_Icc.mp hge
  refine ⟨by positivity,fun X hx hu => small _ W (le_max_right ..) hx ?_⟩
  rw [mul_comm]
  exact hw hh.1 (by omega) (hu.trans hxn)

#print axioms summed
#print axioms set_mark

end ZwsAudit.Marked
end
