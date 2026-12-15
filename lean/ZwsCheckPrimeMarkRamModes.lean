import ZwsCheckPrimeMarkRamCap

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

variable {ι : Type} {P : DivForm ι}
local notation "τ" => Rougher.tau

def modeGain (n q : ℕ) := if allLow n q then dilation n else 1

lemma mode_gain_one (n q : ℕ) : 1 ≤ modeGain n q := by
  unfold modeGain dilation
  split
  · exact one_le_pow₀ (by norm_num)
  exact le_rfl

lemma Prepared.control (hp : Prepared n P) (hn : 1 ≤ n) (hq : 0 < q) :
    |P.modeAt q| ≤ ramBound n q := by
  have hc (d : ℕ) (hd : d ∈ q.divisors) :
      1*|P.first d| ≤ ramPrice n * τ d ^ 4 := by
    rw [one_mul]
    exact hp.ordinary hn (Nat.pos_of_mem_divisors hd)
  have hh := ram_fraction hq (Subset.refl _) zero_le_one hc
  have h1 : (q.totient:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  change 1 * |Tune.raw q P.first / q.totient| ≤ _ at hh
  rwa [P.recover hq,mul_div_cancel_left₀ _ h1,one_mul] at hh

lemma Prepared.diff (hp : Prepared n P) (hn : 1 ≤ n) (hz : dilation n ≤ n) (hq : 0 < q) :
    modeGain n q * |P.modeAt q - mainMode q * P.avg| ≤ ramBound n q := by
  rw [mode_model P hq]
  refine ram_fraction hq (erase_subset ..) (zero_le_one.trans (mode_gain_one ..)) ?_
  intro d hd
  obtain ⟨hd1,hd2⟩ := mem_erase.mp hd
  have ht := Nat.pos_of_mem_divisors hd2
  rw [modeGain]
  split
  · rename_i hh
    exact hp.low hn hz ht hd1 (fun p h1 h2 => hh p h1 (h2.trans (Nat.dvd_of_mem_divisors hd2)))
  rw [one_mul]
  exact hp.ordinary hn ht

lemma Prepared.model_bound (hp : Prepared n P) (hn : 1 ≤ n) (hz : dilation n ≤ n)
    (hq : 0 < q) : |mainMode q * P.avg| ≤ 2 * ramBound n q := by
  have h1 := hp.diff hn hz hq
  have h2 := hp.control hn hq
  have ht := (le_mul_of_one_le_left (abs_nonneg _) (mode_gain_one ..)).trans h1
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ht,abs_le.mp h2]

lemma ram_point (n : ℕ) (hq : 0 < q) : |Tune.ram n q| ≤ τ q * (q.gcd n:ℝ) := by
  rw [← Tune.ram_eq n hq,Tune.raw,Rougher.tau,← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd => ?_)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le _)).trans ?_
  unfold Tune.hits
  split
  · rename_i h
    rw [Nat.abs_cast]
    exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hq)
      (Nat.dvd_gcd (Nat.dvd_of_mem_divisors hd) h))
  rw [abs_zero]; positivity

#print axioms mode_gain_one
#print axioms Prepared.control
#print axioms Prepared.diff
#print axioms Prepared.model_bound
#print axioms ram_point

end ZwsAudit.PrimeMark
end
