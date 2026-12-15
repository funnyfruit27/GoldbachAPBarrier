import ZwsCheckPrimeMarkMeter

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

def twinHead (z : ℕ) := ∏ p ∈ head z, twin p
def corrFar (n z : ℕ) := ∏ p ∈ (Sieve.factors n).filter (fun q => z < q), corr p

lemma local_repr (hn : 0 < n) (he : Even n) (hp : Nat.Prime p) :
    1-localMass n p = (1-(p:ℝ)⁻¹) * twin p *
      (if p ∈ Sieve.factors n then corr p else 1) * (if p=2 then 2 else 1) := by
  rw [Sieve.mass_prime n hp]
  by_cases h : p = 2
  · subst p
    have ht : 2 ∣ n := even_iff_two_dvd.mp he
    norm_num [twin,Sieve.factors,ht]
  have h2 : 2 < p := by have := hp.two_le;omega
  have h3 : (2:ℝ) < p := by exact_mod_cast h2
  have h4 : 0 < (p:ℝ)-1 := by linarith
  have h5 : 0 < (p:ℝ)-2 := by linarith
  have h6 : 0 < (p:ℝ) := by linarith
  simp only [twin,hp,h2,and_self,ite_true,h,ite_false,mul_one]
  by_cases hv : p ∣ n
  · have hf : p ∈ Sieve.factors n :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hv,hn.ne'⟩,h2⟩
    rw [ite_eq_left hv,ite_eq_left hf,corr]
    field_simp
    ring
  have hf : p ∉ Sieve.factors n := fun hh => hv (corr_spec hh).2.1
  rw [ite_eq_right hv,ite_eq_right hf]
  field_simp
  ring

lemma local_expand (hn : 0 < n) (he : Even n) (hz : 2 ≤ z) :
    Sieve.density (localMass n) (head z) =
      Sieve.base (head z) * twinHead z * truncCorr n (head z) * 2 := by
  have h2 : 2 ∈ head (z:ℝ) := (mem_head (Nat.cast_nonneg _)).mpr
    ⟨by exact_mod_cast hz,Nat.prime_two⟩
  have hI : head (z:ℝ) ∩ Sieve.factors n =
      (head z).filter (· ∈ Sieve.factors n) := by ext; simp
  have hp (r) (hr : r ∈ head (z:ℝ)) := local_repr hn he (Nat.mem_primesLE.mp hr).2
  rw [Sieve.density,prod_congr rfl hp,prod_mul_distrib,prod_mul_distrib,
    prod_mul_distrib,← prod_filter,← hI,prod_ite_eq' _ 2 (fun _ => (2:ℝ)),ite_eq_left h2]
  rfl

lemma full_corr (n z : ℕ) :
    sigma n = 2*(∏' p : ℕ, twin p)*truncCorr n (head z)*corrFar n z := by
  have hI : head (z:ℝ) ∩ Sieve.factors n =
      (Sieve.factors n).filter (fun p => ¬ z < p) := by
    ext p
    simp only [mem_inter,mem_filter,not_lt]
    have hp (h : p ∈ Sieve.factors n) := (corr_spec h).1
    exact ⟨fun h => ⟨h.2,by exact_mod_cast ((mem_head (Nat.cast_nonneg _)).mp h.1).1⟩,
      fun h => ⟨(mem_head (Nat.cast_nonneg _)).mpr ⟨by exact_mod_cast h.2,hp h.1⟩,h.1⟩⟩
  rw [truncCorr,hI,corrFar,mul_assoc (2 * _),mul_comm _ (∏ p ∈ (Sieve.factors n).filter
    (fun q => z < q), corr p),prod_filter_mul_prod_filter_not]
  rfl

#print axioms local_repr
#print axioms local_expand
#print axioms full_corr

end ZwsAudit.PrimeMark
end
