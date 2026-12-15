import ZwsCheckPrimeMarkEulerLimit
import ZwsCheckPrimeMarkPrimeLimit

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
open SpectralChen.Wave

def normalizedAt (n i : ℕ) :=
  log n / log (cut n i) * (log (cut n i)*Sieve.base (head (cut n i))) *
  twinHead (cut n i) / ((∏' p : ℕ, twin p) * corrFar n (cut n i)) / 4

lemma twin_pos : 0 < (∏' p : ℕ, twin p) := by
  rw [product_eq]
  exact (by norm_num : (0:ℝ)<1/2).trans_le primeProduct_lower

lemma exact_density (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ cut n i) :
    expectedAt n i = normalizedAt n i * capacityAt n := by
  have hx := Real.log_pos (show (1:ℝ)<cut n i by exact_mod_cast (by omega : 1 < cut n i))
  have ht := twin_pos
  have hs := zero_lt_one.trans_le (corrFar_control (by omega : 1 ≤ n) hz).1
  rw [expectedAt,normalizedAt,capacityAt,fullScale,localFactor,
    local_expand (by omega) ev (by omega),full_corr n (cut n i)]
  field_simp

lemma full_limit (i : ℕ) :
    Tendsto (fun n => normalizedAt n i) atTop (𝓝 (mConst*(2:ℝ)^i)) := by
  have h1 := ((index_tends i).mul (mertens_tends i)).mul (twinHead_tends.comp (cut_grows i))
  have h2 := (tendsto_const_nhds (x:=(∏' p : ℕ, twin p))).mul (corrFar_tends i)
  have ht := twin_pos
  have hh := (h1.div h2 (by positivity)).div_const 4
  rw [show (2:ℝ)^i*(4*mConst)*(∏' p : ℕ, twin p) /
    ((∏' p : ℕ, twin p)*1) / 4 = mConst*(2:ℝ)^i by field_simp] at hh
  exact hh

theorem scale_precision (i : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
    |expectedAt n i - mConst*2^i*capacityAt n| ≤ ε*capacityAt n := by
  filter_upwards [eventually_ge_atTop 2,cut_ge_nat i 4,
    Metric.tendsto_nhds.mp (full_limit i) ε he] with n hn hz h ev
  rw [Real.dist_eq] at h
  rw [exact_density hn ev hz,← sub_mul,abs_mul,abs_of_nonneg (capacity_nonneg hn ev)]
  exact mul_le_mul_of_nonneg_right h.le (capacity_nonneg hn ev)

#print axioms twin_pos
#print axioms exact_density
#print axioms full_limit
#print axioms scale_precision

end ZwsAudit.PrimeMark
end
