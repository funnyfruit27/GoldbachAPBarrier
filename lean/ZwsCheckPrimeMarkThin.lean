import ZwsCheckPrimeMarkCensus
import ZwsCheckPrimeMarkExactDensity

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

def widthAt (v : ℕ) : ℝ := 1 / 2^v
def startAt (n : ℕ) := cut n 6 ^ 18
def firstBand (n v : ℕ) := (Nat.primesLE (startAt n * cut n v)).filter (fun r => startAt n < r)
def logBand (n v : ℕ) := ∑ r ∈ firstBand n v, Abel.primeWeight r

lemma width_pos (v : ℕ) : 0 < widthAt v := by unfold widthAt; positivity

lemma width_le (hv : 6 ≤ v) : widthAt v ≤ 1/64 :=
  one_div_le_one_div_of_le (by norm_num) (le_trans
    (by norm_num : (64:ℝ) ≤ 2^6) (pow_le_pow_right₀ (by norm_num) hv))

lemma in_first : r ∈ firstBand n v ↔ r.Prime ∧ startAt n < r ∧ r ≤ startAt n * cut n v := by
  simp only [firstBand,mem_filter,Nat.mem_primesLE]
  tauto

lemma first_sub (n : ℕ) (hv : 6 ≤ v) : firstBand n v ⊆ growers n := by
  intro r hr
  obtain ⟨hp,hk,hm⟩ := in_first.mp hr
  refine ProductBox.in_slice.mpr ⟨hp,hk,hm.trans ?_⟩
  rw [pow_succ]
  exact Nat.mul_le_mul_left _ (cut_dec n hv)

lemma first_exact (hz : 1 ≤ cut n v) :
    logBand n v = Abel.weightSum (startAt n*cut n v) - Abel.weightSum (startAt n) := by
  have ht : (Nat.primesLE (startAt n*cut n v)).filter (fun r => ¬ startAt n < r) =
      Nat.primesLE (startAt n) := by
    ext r
    simp only [mem_filter,Nat.mem_primesLE,not_lt]
    have hx := Nat.le_mul_of_pos_right (startAt n) hz
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hx,h.2⟩,h.1⟩⟩
  have h := sum_filter_add_sum_filter_not (Nat.primesLE (startAt n*cut n v))
    (fun r => startAt n < r) Abel.primeWeight
  rw [ht] at h
  exact eq_sub_of_add_eq h

lemma cut_accuracy (hn : 1 ≤ n) (hz : 2 ≤ cut n v) :
    log (cut n v) ≤ widthAt v * log n ∧ widthAt v * log n ≤ log (cut n v)+log 2 := by
  have hh : (1:ℝ) < cut n v := by exact_mod_cast hz
  have ht := log_pos hh
  obtain ⟨h1,h2⟩ := index_cmp hn hz
  rw [le_div_iff₀ ht] at h1
  rw [div_le_iff₀ ht,add_mul,div_mul_cancel₀ _ ht.ne'] at h2
  rw [widthAt,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity : 0 < (2:ℝ)^v),
    div_le_iff₀ (by positivity : 0 < (2:ℝ)^v)]
  constructor <;> linarith only [h1,h2]

lemma log_band_error (hv : 6 ≤ v) (hn : 1 ≤ n) (hz : 2 ≤ cut n v) :
    |logBand n v - widthAt v * log n| ≤ 2*Abel.toll + log 2 := by
  have hy : 1 ≤ cut n 6 := le_trans (by omega : 1 ≤ cut n v) (cut_dec n hv)
  have h0 : 1 ≤ startAt n := one_le_pow₀ hy
  have hz' : 1 ≤ cut n v := by omega
  have h1 := Abel.first_prime (Nat.mul_pos h0 hz')
  have h2 := Abel.first_prime h0
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at h1
  rw [first_exact hz',abs_le]
  have ht := cut_accuracy hn hz
  have hs : 0 ≤ log 2 := log_nonneg (by norm_num)
  constructor <;> linarith only [abs_le.mp h1,abs_le.mp h2,ht,hs]

#print axioms width_pos
#print axioms width_le
#print axioms in_first
#print axioms first_sub
#print axioms first_exact
#print axioms cut_accuracy
#print axioms log_band_error

end ZwsAudit.PrimeMark
end
