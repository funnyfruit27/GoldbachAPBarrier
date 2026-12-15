import ZwsCheckPrimeMarkBalance
import ZwsCheckSieveCeiling
import ZwsCheckSieveCompare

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

def localFactor (n i : ℕ) := Sieve.density (localMass n) (head (cut n i))
def fullScale (n i : ℕ) := log n * localFactor n i
def expectedAt (n i : ℕ) := (n:ℝ)*fullScale n i/4

lemma localFactor_pos (ev : Even n) (i : ℕ) : 0 < localFactor n i :=
  density_pos ev fun _ h => (Nat.mem_primesLE.mp h).2

lemma scale_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ∀ᶠ n : ℕ in atTop, Even n →
      fullScale n i ≤ C * 2^i * sigma n := by
  let c := exp (-Real.eulerMascheroniConstant)
  have hc : 0 < c := exp_pos _
  refine ⟨8*c,by positivity,?_⟩
  intro i
  have ht : Tendsto (fun n : ℕ => ((cut n i):ℝ)) atTop atTop :=
    tendsto_atTop.2 fun A => by simpa only [pow_zero,mul_one] using cut_large i 0 A
  have hl := mertens_third_theorem_tendsto.comp ht
  filter_upwards [eventually_ge_atTop 2,cut_ge_nat i 4,hl.eventually
    (gt_mem_nhds (show c < 2*c by linarith))] with n hn hz h ev
  let P := head (cut n i)
  have hb : log (cut n i) * Sieve.base P ≤ 2*c := le_of_lt h
  have hp (p) (h : p ∈ P) := (Nat.mem_primesLE.mp h).2
  have hs := Real.log_pos (show (1:ℝ) < cut n i by exact_mod_cast (by omega : 1 < cut n i))
  have he := (div_le_iff₀ hs).mp (log_ratio (by omega : 1 ≤ n) hz)
  have hw := mul_le_mul_of_nonneg_right he (base_nonnegative hp)
  have hh := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2:ℝ)^(i+1))
  have hu : log n * Sieve.base P ≤ 4*c*2^i := by
    rw [pow_succ] at hw hh
    linarith only [hw,hh]
  have hf := mul_le_mul_of_nonneg_left (density_ceiling (by omega : 0 < n) ev hp) (log_nn n)
  refine hf.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hu (zero_le_one.trans (sigma_ge hn ev))]

lemma both_scales :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ i : ℕ, ∀ᶠ n : ℕ in atTop, Even n →
      c*2^i*capacityAt n ≤ expectedAt n i ∧ expectedAt n i ≤ C*2^i*capacityAt n := by
  obtain ⟨c,hc,h⟩ := rough_density
  obtain ⟨C,hC,ht⟩ := scale_upper
  refine ⟨c/4,C/4,by positivity,by positivity,?_⟩
  intro i
  filter_upwards [h i,ht i] with n h1 h2 ev
  have hs : c*2^i*sigma n ≤ fullScale n i := h1 ev
  unfold capacityAt expectedAt
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left (h2 ev) (Nat.cast_nonneg n)]

#print axioms localFactor_pos
#print axioms scale_upper
#print axioms both_scales

end ZwsAudit.PrimeMark
end
