import ZwsCheckRougherMain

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

open scoped Pointwise

lemma sum_coprime_divisors (h : r.Coprime s) (f : ℕ → ℝ) :
    ∑ d ∈ (r*s).divisors, f d =
      ∑ a ∈ r.divisors, ∑ b ∈ s.divisors, f (a*b) := by
  have he : (r*s).divisors =
      (r.divisors ×ˢ s.divisors).image (fun t => t.1 * t.2) := by
    rw [← Finset.mul_def,Nat.divisors_mul]
  rw [he,sum_image h.mul_injOn_divisors,sum_product]

lemma multiply_weight (h : r.Coprime s) (ha : a ∈ r.divisors) (hb : b ∈ s.divisors) :
    weight (r*s) (a*b) = weight r a * weight s b := by
  have hc := (h.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hb)
  simp only [weight,coeff_mul h,mob_mul hc,Nat.cast_mul]
  ring

def unshifted (r : ℕ) := ∑ d ∈ r.divisors, weight r d

lemma unshifted_mul (h : a.Coprime b) :
    unshifted (a*b) = unshifted a * unshifted b := by
  rw [unshifted,unshifted,unshifted,sum_coprime_divisors h,sum_mul]
  exact sum_congr rfl fun c hc => by
    rw [mul_sum]
    exact sum_congr rfl fun d hd => multiply_weight h hc hd

theorem unshifted_mob (q : ℕ) : unshifted q = mob q := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => simp [unshifted]
  | one => simp [unshifted,weight]
  | prime_pow p k hp hk =>
    by_cases h : k = 1
    · rw [h,pow_one,unshifted,hp.divisors,sum_pair hp.one_lt.ne]
      have hu : (1:ℝ) < p := by exact_mod_cast hp.one_lt
      simp only [weight,coeffp hp,mobp hp,mob1,Nat.cast_one]
      field_simp
      ring
    have ht : 2 ≤ k := by omega
    simp [unshifted,weight,coeffpow hp ht,mobpow hp ht]
  | coprime a b _ _ h ha hb =>
    rw [unshifted_mul h,ha,hb,mob_mul h]

#print axioms sum_coprime_divisors
#print axioms multiply_weight
#print axioms unshifted_mob

end ZwsAudit.Marked
end
