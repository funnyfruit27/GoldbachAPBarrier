import ZwsCheckPrimeMarkPolarMean
import ZwsCheckPrimeMarkPolarVolume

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

def polarKernel (n p D E : ℕ) := log p * polarGram n D E p - 1
def polarUnit (n : ℕ) := 16 * ramEnv n ^ 42

lemma log_to_ram (n : ℕ) : log n ≤ ramEnv n := by
  have ht : n ≤ n*n := by cases n with
    | zero => exact le_rfl
    | succ m => exact Nat.le_mul_of_pos_right _ (by omega)
  exact (log_order ht).trans ((le_add_of_nonneg_left zero_le_one).trans (env_big _))

lemma polar_bound (hw : RamWindow n D) (hu : RamWindow n E) (he : E ≤ D)
    (hl : 1 ≤ log n) (ht : dilation n ≤ n) (hp : p ≤ n) (hm : 1 ≤ log p) :
    |polarMean n D E p| ≤ polarUnit n ∧
    dilation n * |polarMean n D E p - -polarKernel n p D E| ≤ polarUnit n ∧
    |-polarKernel n p D E| ≤ 2*polarUnit n := by
  have h1 := ram_one n
  have h2 := hw.large
  have hz : |polarMean n D E p| ≤ polarUnit n :=
    ((polar_prepared hw he hp).avg_bound (by omega)).trans
      (mul_le_mul (by norm_num : (8:ℝ) ≤ 16) (pow_le_pow_right₀ h1 (by decide : 25 ≤ 42))
        (by positivity) (by positivity))
  have hv : dilation n * |polarMean n D E p - -polarKernel n p D E| ≤ polarUnit n := by
    rw [polar_exact_mean hw hu hm,polarKernel,neg_sub,sub_sub_sub_cancel_left,abs_sub_comm,
      ← mul_sub,abs_mul,abs_of_nonneg (log_nn _),mul_left_comm]
    exact (mul_le_mul ((log_order hp).trans (log_to_ram n)) (polar_rare hw hu hl p ht)
      (mul_nonneg (dilation_pos n).le (abs_nonneg _)) (zero_le_one.trans h1)).trans_eq
        (by rw [polarUnit];ring)
  refine ⟨hz,hv,?_⟩
  have h3 := (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ dilation n from
    one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hv
  have hy := abs_sub_le (-polarKernel n p D E) (polarMean n D E p) 0
  rw [sub_zero,sub_zero,abs_sub_comm (-polarKernel n p D E)] at hy
  linarith only [hy,h3,hz]

lemma polar_unit_rate (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 3*1*polarUnit n ^ 2 ≤ dilation n * (ε / log n ^ A) := by
  filter_upwards [eventually_ge_atTop 1,logNatTop.eventually (eventually_ge_atTop 1),
    log_dilution 84 A (3*(16*(2*logScale)^42)^2) he] with n hn hl hh
  have hh1 := ram_one n
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hh1)
    (ram_env_compare hn hl) 42) (by norm_num : (0:ℝ) ≤ 16)
  rw [polarUnit,mul_one]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2)
    (by norm_num : (0:ℝ) ≤ 3)).trans (le_trans ?_ hh)
  exact le_of_eq (by ring)

theorem polar_product_rate (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ D E H F, polarRange n α D E → polarRange n α H F →
      ∀ p ∈ centralZone n, |polarMean n D E p * polarMean n H F (n-p) -
        polarKernel n p D E * polarKernel n (n-p) H F| ≤ ε / log n ^ A := by
  filter_upwards [ram_window ha,dilution,logNatTop.eventually (eventually_ge_atTop 1),
    polar_unit_rate A he] with n hw ht hl hh D E H F hd hf p hp
  obtain ⟨_,h1,_,_,h2,h3⟩ := zone_info (hw _ hd.1).large hp
  obtain ⟨_,h4,h5⟩ := polar_bound (hw _ hd.1) (hw _ hd.both) (mem_Icc.mp hd.2).2 hl
    (ht.1.trans ht.2) h1.le h2
  obtain ⟨h6,h7,_⟩ := polar_bound (hw _ hf.1) (hw _ hf.both) (mem_Icc.mp hf.2).2 hl
    (ht.1.trans ht.2) (Nat.sub_le n p) h3
  have hy := product_switch (dilation_pos n).le zero_le_one ((abs_nonneg _).trans h6)
    h5 h6 h4 h7 (by norm_num : |(1:ℝ)| ≤ 1)
  rw [one_mul,one_mul,neg_mul_neg] at hy
  exact le_of_mul_le_mul_left (hy.trans hh) (dilation_pos n)

#print axioms log_to_ram
#print axioms polar_bound
#print axioms polar_unit_rate
#print axioms polar_product_rate

end ZwsAudit.PrimeMark
end
