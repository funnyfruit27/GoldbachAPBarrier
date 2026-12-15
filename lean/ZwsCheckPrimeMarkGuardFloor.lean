import ZwsCheckPrimeMarkGuardOdds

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

lemma height_basic (hr : R ≤ X) : levelSum R ≤ guardHeight (Nat.primesLE X) basicHit R := by
  let A := (Icc 1 R).filter Squarefree
  have eq : levelSum R = ∑ d ∈ A, Zero.coeff d := by
    refine (sum_subset (filter_subset Squarefree (Icc 1 R)) ?_).symm
    intro d hd hu
    have h : ¬Squarefree d := fun hs => hu (mem_filter.mpr ⟨hd,hs⟩)
    simp [Zero.coeff,Balance.mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
  have ht (d : ℕ) (hd : d ∈ A) : modulus d.primeFactors = d :=
    Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2
  rw [eq,guardHeight]
  refine sum_le_sum_of_injOn Nat.primeFactors ?_ ?_ ?_ ?_
  · intro d hd e he heq
    exact (ht d hd).symm.trans ((congrArg modulus heq).trans (ht e he))
  · refine image_subset_iff.mpr fun d hd => mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩
    · intro p hp
      have hi := mem_Icc.mp (mem_filter.mp hd).1
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hi.1
        (Nat.dvd_of_mem_primeFactors hp)).trans (hi.2.trans hr),Nat.prime_of_mem_primeFactors hp⟩
    rw [ht d hd]
    exact (mem_Icc.mp (mem_filter.mp hd).1).2
  · intro d hd
    rw [odds_basic (fun _ hh => Nat.prime_of_mem_primeFactors hh),ht d hd]
  intro D hD _
  exact odds_nonneg (basic_sane fun p hp => (Nat.mem_primesLE.mp hp).2)
    (mem_powerset.mp (mem_filter.mp hD).1)

lemma basicHit_estimate (hr : R ≤ X) :
    unitFraction X.factorial * levelSum R ≤ hitCDF (Nat.primesLE X) basicHit R 1 := by
  have hn (p : ℕ) (hp : p ∈ Nat.primesLE X) : basicHit p < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt)
  rw [hitCDF_height _ hn]
  have hv : unitFraction X.factorial = Sieve.density basicHit (Nat.primesLE X) := fact_fraction X
  exact (mul_le_mul_of_nonneg_left (height_basic hr) (fraction_pos (Nat.factorial_pos X)).le).trans_eq
    (by rw [hv])

lemma level_lower_log (hx : 1 ≤ X) : log X - levelPrice ≤ levelSum X := by
  have hh := Strip.translate hx hx
  rw [Nat.div_self hx,div_self (by positivity : (X:ℝ) ≠ 0),Real.one_rpow] at hh
  rw [levelPrice]
  linarith only [(abs_le.mp hh).2,level_nn 1]

#print axioms height_basic
#print axioms basicHit_estimate
#print axioms level_lower_log

end ZwsAudit.PrimeMark
end
