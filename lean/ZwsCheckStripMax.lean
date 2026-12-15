import ZwsCheckStripApprox

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

open scoped ArithmeticFunction.zeta

lemma log_divisors_nn (m p : ℕ) :
    0 ≤ ∑ d ∈ m.divisors, mob d * (log p - log d) := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul]
  have hu : (∑ d ∈ m.divisors, mob d * log d) = -Λ m := by
    simpa only [mob, ArithmeticFunction.log_apply] using
      (ArithmeticFunction.sum_moebius_mul_log_eq (n:=m))
  have hv : 0 ≤ ∑ d ∈ m.divisors, mob d := by
    unfold mob
    rw [← Int.cast_sum,← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta]
    by_cases hm : m = 1 <;> simp [hm]
  rw [hu,sub_neg_eq_add]
  exact add_nonneg (mul_nonneg hv (log_nn _)) ArithmeticFunction.vonMangoldt_nonneg

def eligible (Q p : ℕ) := p.divisors.filter (fun u => u ≤ Q)

lemma no_loss (hp : 0 < p) (hd : d ∈ eligible Q p)
    (hs : Squarefree p) (ha : ∀ r ∈ eligible Q p, Nat.Prime r → r ∣ d) :
    0 ≤ plain Q p := by
  obtain ⟨hu,hv⟩ := mem_filter.mp hd
  have hh := Nat.dvd_of_mem_divisors hu
  have ht : eligible Q p = d.divisors := by
    ext e
    constructor
    · intro he
      obtain ⟨hx,hy⟩ := mem_filter.mp he
      have he1 := Nat.dvd_of_mem_divisors hx
      have he2 := hs.squarefree_of_dvd he1
      have hq : modulus e.primeFactors ∣ d := by
        apply (mod_dvd (fun _ hr => Nat.prime_of_mem_primeFactors hr)).mpr
        intro r hr
        obtain ⟨hw,hr1,_⟩ := Nat.mem_primeFactors.mp hr
        exact ha r (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans hr1 he1,hp.ne'⟩,
          (Nat.le_of_dvd (Nat.pos_of_mem_divisors hx) hr1).trans hy⟩) hw
      rw [show modulus e.primeFactors = e from Nat.prod_primeFactors_of_squarefree he2] at hq
      exact Nat.mem_divisors.mpr ⟨hq,(Nat.pos_of_mem_divisors hu).ne'⟩
    intro he
    have h1 := Nat.dvd_of_mem_divisors he
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans h1 hh,hp.ne'⟩,
      (Nat.le_of_dvd (Nat.pos_of_mem_divisors hu) h1).trans hv⟩
  unfold eligible at ht
  simp only [plain,mul_ite,mul_zero,← sum_filter,ht]
  exact log_divisors_nn _ _

#print axioms log_divisors_nn
#print axioms no_loss

end ZwsAudit.Strip
end
