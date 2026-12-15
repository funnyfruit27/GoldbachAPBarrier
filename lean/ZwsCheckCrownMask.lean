import ZwsCheckCrownCover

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

lemma inclusion_abs (M d : ℕ) : |inclusion M d| ≤ 1 := by
  unfold inclusion
  split
  · exact Zero.mob_le d
  simp

def multiplier (M K : ℕ) (v : ℕ × ℕ) := inclusion M v.1 * inclusion K v.2

lemma disk_ok (M K : ℕ) (F : Finset (ℕ × ℕ)) : disk F (multiplier M K) := by
  intro v _
  rw [multiplier,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inclusion_abs M _)).trans
    (inclusion_abs K _)

lemma mask_slice (hy : 1 ≤ border n i) (hm : smoothAt (border n i) M)
    (hp : node n i p) (hx : beyond z p) :
    gate M p = ∑ d ∈ words z (radius n i), inclusion M d * divides d p := by
  rw [Rougher.complete hp.1 M]
  simp only [Rougher.tally,divides,mul_ite,mul_one,mul_zero,← sum_filter]
  have hu : (words z (radius n i)).filter (fun d => d ∣ p) ⊆ p.divisors :=
    fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hp.1.ne'⟩
  symm
  apply sum_subset hu
  intro d hd he
  have hv := Nat.dvd_of_mem_divisors hd
  unfold inclusion
  rw [ite_eq_right]
  intro hh
  apply he
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hd,detected hy hm hp hv hh⟩,?_,?_⟩,hv⟩
  · exact hp.2.2.2.1.squarefree_of_dvd hv
  exact fun q hq h => hx _ hq (dvd_trans h hv)

#print axioms disk_ok
#print axioms mask_slice

end ZwsAudit.Crown
end
