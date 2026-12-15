import ZwsCheckPrimeMarkGuardLimit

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

variable [NeZero M]

lemma guard_linear (n : ℕ) (hU : U ⊆ M.primeFactors) (f g : ℕ → ℝ) :
    (∑ u : (ZMod M)ˣ, ∏ p ∈ U, (f p * Sieve.flag (twinVal n u) p + g p)) / (M.totient:ℝ) =
      ∏ p ∈ U, (f p * localMass n p + g p) := by
  simp only [prod_add,prod_mul_distrib]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun D hD => ?_
  have hs (p) (hp : p ∈ D) := Nat.prime_of_mem_primeFactors (hU (mem_powerset.mp hD hp))
  have hd : modulus D ∣ M := (mod_dvd hs).mpr
    (fun _ h => Nat.dvd_of_mem_primeFactors (hU (mem_powerset.mp hD h)))
  let _ : NeZero (modulus D) := ⟨(mod_pos hs).ne'⟩
  simp only [twinVal,flag_mod _ hs,Sieve.mass_product _ hs,← sum_mul,← mul_sum]
  rw [mul_div_right_comm,mul_div_assoc,flag_average hd]

lemma guard_product (n : ℕ) (hU : U ⊆ M.primeFactors) (F : ℕ → ℝ → ℝ) :
    (∑ u : (ZMod M)ˣ, ∏ p ∈ U, F p (Sieve.flag (twinVal n u) p)) / (M.totient:ℝ) =
      ∏ p ∈ U, (localMass n p * F p 1 + (1-localMass n p)*F p 0) := by
  let f (p : ℕ) := F p 1 - F p 0
  let g (p : ℕ) := F p 0
  refine Eq.trans ?_ ((guard_linear n hU f g).trans ?_)
  · refine congrArg (fun a : ℝ => a/(M.totient:ℝ)) (sum_congr rfl fun u _ => ?_)
    exact prod_congr rfl fun p _ => by unfold f g Sieve.flag;split <;> ring
  exact prod_congr rfl fun p _ => by unfold f g;ring

#print axioms guard_linear
#print axioms guard_product

end ZwsAudit.PrimeMark
end
