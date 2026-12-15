import ZwsCheckPrimeMarkTiltCoat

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

lemma coat_hit (n : ℕ) (hp : p ∈ U) (hd : p ∣ t) :
    oneCoat n t U = (1-localMass n p)*Sieve.density (Sieve.flag t) (U.erase p) := by
  have h := coat_insert n t (notMem_erase p U)
  rw [insert_erase hp,show Sieve.flag t p = 1 from ite_eq_left hd,sub_self,zero_mul,zero_add] at h
  exact h

lemma coat_bounds (n t : ℕ) (hs : (∑ q ∈ U, localMass n q) ≤ 1) :
    0 ≤ oneCoat n t U ∧ oneCoat n t U ≤ 1 := by
  have ht (q) : 0 ≤ localMass n q := by unfold localMass; split <;> positivity
  by_cases hh : Sieve.survives U t
  · rw [coat_clear n hh]
    exact ⟨sub_nonneg.mpr hs,sub_le_self _ (sum_nonneg fun q _ => ht q)⟩
  unfold Sieve.survives at hh
  push Not at hh
  obtain ⟨p,hp,hd⟩ := hh
  have hv := (single_le_sum (f:=localMass n) (fun q _ => ht q) hp).trans hs
  rw [coat_hit n hp hd,Sieve.mass_flag]
  split
  · rw [mul_one]
    exact ⟨sub_nonneg.mpr hv,sub_le_self _ (ht p)⟩
  simp

variable [NeZero M] [NeZero d]

lemma split_coat (hd : d ∣ M) (hs : U ⊆ M.primeFactors)
    (hc : ∀ p ∈ U, ¬ p ∣ d) (n : ℕ) (f : ZMod d → ℝ) :
    (∑ u, unitProbe hd f u * oneCoat n (twinVal n u) U) =
      (∑ u, unitProbe hd f u)*Sieve.density (localMass n) U := by
  have hh (q) (hq : q ∈ U) :
      (∑ u, unitProbe hd f u * ((1-localMass n q)*
        Sieve.density (Sieve.flag (twinVal n u)) (U.erase q))) =
      (∑ u, unitProbe hd f u)*Sieve.density (localMass n) U := by
    simp_rw [mul_left_comm (unitProbe hd f _) (1-localMass n q),← mul_sum]
    rw [split_clean hd ((erase_subset q U).trans hs)
      (fun _ h => hc _ (mem_erase.mp h).2),mul_left_comm,density_drop _ hq]
  simp only [oneCoat,mul_add,mul_sum,sum_add_distrib]
  rw [sum_comm (t:=U),sum_congr rfl hh,sum_const,nsmul_eq_mul]
  simp_rw [mul_left_comm (unitProbe hd f _) (1-(U.card:ℝ)),← mul_sum,split_clean hd hs hc]
  ring

#print axioms coat_hit
#print axioms coat_bounds
#print axioms split_coat

end ZwsAudit.PrimeMark
end
