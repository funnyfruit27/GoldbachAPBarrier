import ZwsCheckAbelStrip

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Abel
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
open ZwsAudit.Pivot hiding Remaining
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma word_value (F : ℕ → ℝ) (hd : d ∈ words z Q) :
    log d * ((d:ℝ)⁻¹ * F d) =
      ∑ p ∈ Nat.primesLE Q, if p ∣ d then log p * ((d:ℝ)⁻¹ * F d) else 0 := by
  have hi : (Nat.primesLE Q).filter (· ∣ d) = d.primeFactors := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp (in_word hd)
    ext p
    simp only [mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.2,h.2,by omega⟩,fun h => ⟨⟨(Nat.le_of_dvd ha h.2.1).trans hb,
      h.1⟩,h.2.1⟩⟩
  rw [← sum_filter,hi,← sum_mul,Sieve.log_factors,Nat.prod_primeFactors_of_squarefree
    (mem_filter.mp hd).2.1]

theorem strip_all (z Q : ℕ) (F : ℕ → ℝ) (hF : ∀ d, 0 ≤ F d) :
    ∑ d ∈ words z Q, log d * ((d:ℝ)⁻¹ * F d) ≤
      ∑ a ∈ words z Q, (a:ℝ)⁻¹ * ∑ p ∈ Nat.primesLE (Q/a), primeWeight p * F (a*p) := by
  rw [sum_congr rfl (fun d hd => word_value F hd),sum_comm]
  simp only [← sum_filter]
  refine (sum_le_sum fun _ hp => strip_one (z:=z) hp F hF).trans_eq ?_
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have h : (Nat.primesLE Q).filter (· ≤ Q/a) = Nat.primesLE (Q/a) := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE]
    have := Nat.div_le_self Q a
    grind
  rw [← sum_filter,h,mul_sum]

#print axioms word_value
#print axioms strip_all

end ZwsAudit.Abel
end
