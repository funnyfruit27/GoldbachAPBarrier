import ZwsCheckPrimeMarkTax
import ZwsCheckPrimeMarkRow
import ZwsCheckPrimeMarkMertens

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

def CapAt (n i : ℕ) (C : ℝ) :=
    ∀ R : ℕ, 0 < R → beyond (cut n i) R → R^2 ≤ n →
    ∀ U : Finset ℕ, (∀ p ∈ U, Twins.both n (cut n i) p) →
      (∀ p ∈ U, R ∣ p ∧ beyond (cut n 6) p) →
      U.card * log n ^ 2 ≤ C * 2^i * capacityAt n / R

def price (D Q : ℕ) := ∑ r ∈ later D Q, (r:ℝ)⁻¹

lemma product_range (hr : r ∈ later D (standard n)) (hs : s ∈ later D (standard n))
    (ht : z ≤ D) : 0 < r*s ∧ beyond z (r*s) ∧ (r*s)^2 ≤ n := by
  obtain ⟨ha,hb,hc⟩ := in_later.mp hr
  obtain ⟨hd,he,hf⟩ := in_later.mp hs
  refine ⟨Nat.mul_pos ha.pos hd.pos,?_,?_⟩
  · intro p hp hv
    rcases hp.dvd_mul.mp hv with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hp ha).mp h]
      exact ht.trans_lt hb
    rw [(Nat.prime_dvd_prime_iff_eq hp hd).mp h]
    exact ht.trans_lt he
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul hc hf) _).trans ?_
  rw [← sq,← pow_mul,std_cut]
  exact (brackets n 2).1

theorem volume (hh : CapAt n i C) (hz : cut n i ≤ D)
    (hg : ∀ p ∈ U, Twins.both n (cut n i) p) (hu : ∀ p ∈ U, beyond (cut n 6) p) :
    ∑ p ∈ U, fare D (standard n) p * log n ^ 2 ≤
      C * 2^i * capacityAt n * price D (standard n) ^ 2 := by
  unfold fare price
  rw [sq (∑ r ∈ later D (standard n), (r:ℝ)⁻¹),sum_mul,mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun r hr => ?_
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨ha,hb,hc⟩ := product_range hr hs hz
  have ht := hh _ ha hb hc (U.filter (fun p => r*s ∣ p))
    (fun p hp => hg p (mem_filter.mp hp).1)
    (fun p hp => ⟨(mem_filter.mp hp).2,hu p (mem_filter.mp hp).1⟩)
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,sum_const,nsmul_eq_mul]
  rw [Nat.cast_mul,div_eq_mul_inv,mul_inv] at ht
  exact ht

#print axioms product_range
#print axioms volume

end ZwsAudit.PrimeMark
end
