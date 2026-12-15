import ZwsCheckPivotDiag

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Pivot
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

theorem harmonic_rough (hQ : Q ≤ n) (z : ℕ) :
    ∑ a ∈ words z Q, (a:ℝ)⁻¹ ≤ eulerCost (later z n) 1 := by
  rw [← price_sets]
  have ht (a : ℕ) (ha : a ∈ words z Q) :
      modulus a.primeFactors = a :=
    Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2.1
  refine sum_le_sum_of_injOn Nat.primeFactors ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro d hd e he heq
    exact (ht d hd).symm.trans ((congrArg modulus heq).trans (ht e he))
  · refine image_subset_iff.mpr fun a ha => mem_powerset.mpr fun q hq => in_later.mpr ?_
    obtain ⟨hd,hc,hg⟩ := mem_filter.mp ha
    obtain ⟨hp,hv,_⟩ := Nat.mem_primeFactors.mp hq
    exact ⟨hp,hg q hp hv,(Nat.le_of_dvd (mem_Icc.mp hd).1 hv).trans
      ((mem_Icc.mp hd).2.trans hQ)⟩
  intro a ha
  rw [ht a ha,one_pow,one_pow,one_div]

theorem mass_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {z Q n : ℕ}, 4 ≤ z → z ≤ n → Q ≤ n →
      (∑ a ∈ words z Q, (a:ℝ)⁻¹) ≤ C * (log n / log z) := by
  obtain ⟨C,hc,h⟩ := cost_power 1
  refine ⟨C,hc,?_⟩
  intro z Q n hz hu hQ
  have he := h hz hu
  rw [Nat.cast_one,one_pow,pow_one] at he
  exact (harmonic_rough hQ z).trans he

#print axioms harmonic_rough
#print axioms mass_bound

end ZwsAudit.Pivot
end
