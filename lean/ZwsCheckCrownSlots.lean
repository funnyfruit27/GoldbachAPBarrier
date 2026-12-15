import ZwsCheckCrownPrice

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Crown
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

def present (Q p : ℕ) (S : Finset ℕ) : ℝ :=
  if modulus S ≤ Q ∧ modulus S ∣ p then 1 else 0

def quantity (W : Finset ℕ) (Q p : ℕ) :=
  ∑ S ∈ W.powerset, present Q p S

lemma present_nonneg (Q p : ℕ) (S : Finset ℕ) : 0 ≤ present Q p S := by
  unfold present
  split <;> norm_num

lemma quantity_nonneg (W : Finset ℕ) (Q p : ℕ) : 0 ≤ quantity W Q p :=
  sum_nonneg fun _ _ => present_nonneg ..

lemma good_index (h : Twins.both n z p) (hd : d ∈ p.divisors) :
    d.primeFactors ∈ (later z n).powerset := by
  refine mem_powerset.mpr fun q hq => in_later.mpr ?_
  obtain ⟨hp,hv,_⟩ := Nat.mem_primeFactors.mp hq
  have hm := dvd_trans hv (Nat.dvd_of_mem_divisors hd)
  exact ⟨hp,h.2.2.1 q hp hm,(Nat.le_of_dvd h.1 hm).trans h.2.1.le⟩

lemma local_cap (h : Twins.both n z p) (hs : Squarefree p) (Q : ℕ) :
    |plain Q p| ≤ quantity (later z n) Q p * log n := by
  have ht (d : ℕ) (hd : d ∈ p.divisors) :
      modulus d.primeFactors = d :=
    Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [quantity,sum_mul]
  refine Finset.sum_le_sum_of_injOn Nat.primeFactors ?_ ?_ ?_ (fun S _ _ => mul_nonneg (present_nonneg ..) (log_nn _))
  · intro d hd e he heq
    exact (ht d hd).symm.trans ((congrArg modulus heq).trans (ht e he))
  · exact image_subset_iff.mpr fun _ h1 => good_index h h1
  intro d hd
  have hm := Nat.dvd_of_mem_divisors hd
  rw [abs_mul,present,ht d hd]
  by_cases hh : d ≤ Q
  · rw [ite_eq_left hh,ite_eq_left (And.intro hh hm),one_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le _)).trans ?_
    have hu := log_order (Nat.le_of_dvd h.1 hm)
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    exact (sub_le_self _ (log_nn d)).trans (log_order h.2.1.le)
  simp [hh]

#print axioms local_cap

end ZwsAudit.Crown
end
