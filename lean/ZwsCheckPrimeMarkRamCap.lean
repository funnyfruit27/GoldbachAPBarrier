import ZwsCheckPrimeMarkRamCharge
import ZwsCheckPrimeMarkRamInvert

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

local notation "τ" => Rougher.tau
variable {ι : Type} {P : DivForm ι}

def dilation (n : ℕ) := (2:ℝ)^sweepDepth n
def allLow (n q : ℕ) := ∀ p, p.Prime → p ∣ q → p ≤ tunedCut n
def ramBound (n q : ℕ) := ramPrice n * τ q^6 / q

lemma dilation_pos (n : ℕ) : 0 < dilation n := by unfold dilation; positivity
lemma ram_bound_nn (n q : ℕ) : 0 ≤ ramBound n q := by
  have := ram_price_nn n
  unfold ramBound
  positivity

lemma Prepared.ordinary (hp : Prepared n P) (hn : 1 ≤ n) (ht : 0 < t) :
    |P.first t| ≤ ramPrice n * τ t ^ 4 := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  simpa only [one_mul] using hp.bound hn ht zero_le_one hh
    (fun _ hr _ => tau_one (Nat.mul_pos ht hr))

lemma Prepared.low (hp : Prepared n P) (hn : 1 ≤ n) (hz : dilation n ≤ n)
    (ht : 0 < t) (hv : t ≠ 1) (hl : allLow n t) :
    dilation n * |P.first t| ≤ ramPrice n * τ t ^ 4 := by
  refine hp.bound hn ht (dilation_pos n).le hz ?_
  intro r hr h
  have hg : ¬beyond (tunedCut n) (t*r) := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hv
    exact fun hu => (hu p hp (dvd_mul_of_dvd_left hd r)).not_ge (hl p hp hd)
  have hw : sweepDepth n < num (t*r) :=
    lt_of_not_ge (fun hu => h (hp.sift _ (Nat.mul_pos ht hr) hu hg))
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw.le).trans
    (omega_tau (Nat.mul_pos ht hr))

lemma ram_fraction (hq : 1 ≤ q) {f : ℕ → ℝ} (hs : U ⊆ q.divisors)
    (ht : 0 ≤ T) (hf : ∀ d ∈ U, T * |f d| ≤ ramPrice n * τ d ^ 4) :
    T * |(∑ d ∈ U, mob (q/d) * f d) / q.totient| ≤ ramBound n q := by
  have h1 := ram_price_nn n
  have h2 := tau_nn q
  have hh : T * |∑ d ∈ U, mob (q/d) * f d| ≤ τ q * (ramPrice n * τ q ^ 4) := by
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) ht).trans ?_
    rw [mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card hs)) (by positivity : 0 ≤ ramPrice n * τ q ^ 4))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun d hd => ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le _))
      ht).trans ((hf d hd).trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tau_nn _)
      (divides_tau hq (Nat.dvd_of_mem_divisors (hs hd))) _) h1
  rw [abs_div,Nat.abs_cast,← mul_div_assoc]
  refine (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)).trans ?_
  have hc := mul_le_mul_of_nonneg_left (card_price q)
    (by positivity : 0 ≤ τ q * (ramPrice n * τ q ^ 4))
  rw [ramBound,le_div_iff₀ (by positivity : (0:ℝ) < q)]
  change _ ≤ _ * τ q at hc
  exact le_trans (le_of_eq (by ring)) (hc.trans_eq (by ring))

#print axioms dilation_pos
#print axioms ram_bound_nn
#print axioms Prepared.ordinary
#print axioms Prepared.low
#print axioms ram_fraction

end ZwsAudit.PrimeMark
end
