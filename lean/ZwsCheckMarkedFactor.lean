import ZwsCheckMarkedWeight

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

def marker (n e q : ℕ) :=
  ∑ d ∈ q.divisors, weight q d * localMass n (e.lcm d)

def attached (n e X : ℕ) := block X (fun d => localMass n (e.lcm d))

lemma mass_separate (n : ℕ) (ha : a ∣ e) (hb : b.Coprime e) :
    localMass n (e.lcm (a*b)) = localMass n e * localMass n b := by
  have hh : e.lcm (a*b) = e*b := by
    refine Nat.dvd_antisymm (Nat.lcm_dvd (dvd_mul_right ..) (Nat.mul_dvd_mul_right ha _)) ?_
    rw [← hb.symm.lcm_eq_mul]
    exact Nat.lcm_dvd (Nat.dvd_lcm_left ..)
      (dvd_trans (dvd_mul_left ..) (Nat.dvd_lcm_right ..))
  rw [hh,mass_mult _ hb.symm]

theorem mark_product (n : ℕ) (hr : r ∣ e) (hs : s.Coprime e) :
    marker n e (s*r) = localMass n e * mob r * singularTermBinary s n := by
  have hc := hs.coprime_dvd_right hr
  rw [marker,mul_comm s r,sum_coprime_divisors hc.symm,← mixed,← unshifted_mob r,
    unshifted,mul_sum r.divisors,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [multiply_weight hc.symm ha hb,mass_separate n
    (dvd_trans (Nat.dvd_of_mem_divisors ha) hr) (hs.coprime_dvd_left (Nat.dvd_of_mem_divisors hb))]
  ring

theorem mark_zero (n e : ℕ) (hs : ¬(q / q.gcd e).Coprime e) :
    marker n e q = 0 := by
  have hq : ¬Squarefree q := fun h => hs (Nat.coprime_div_gcd_of_squarefree h)
  have hh : mob q = 0 := by
    rw [mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]
    simp
  simp [marker,weight,Zero.coeff,hh]

#print axioms mass_separate
#print axioms mark_product
#print axioms mark_zero

end ZwsAudit.Marked
end
