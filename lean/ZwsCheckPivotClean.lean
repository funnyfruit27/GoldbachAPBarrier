import ZwsCheckPivotScale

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

lemma clean_small (M d : ℕ) : |Zero.clean M d| ≤ 1 := by
  unfold Zero.clean
  split
  · exact Zero.mob_le d
  simp

lemma clean_pp (M : ℕ) (hp : p.Prime) (hk : 0 < k) :
    sumOver (Zero.clean M) (p^k) = 1 + Zero.clean M p := by
  rw [sumOver,Nat.divisors_prime_pow hp,sum_map]
  change (∑ j ∈ range (k+1), Zero.clean M (p^j)) = _
  suffices (∑ j ∈ range (k+1), Zero.clean M (p^j)) =
      ∑ j ∈ range 2, Zero.clean M (p^j) by
    rw [this]
    simp [sum_range_succ,Zero.clean]
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro j _ hj
  have ht : 2 ≤ j := le_of_not_gt (fun h => hj (mem_range.mpr h))
  simp [Zero.clean,Zero.mobpow hp ht]

lemma over_clean (M x : ℕ) : |sumOver (Zero.clean M) x| ≤ 1 := by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero => simp [sumOver]
  | one => simp [sumOver,Zero.clean]
  | prime_pow p k hp hk =>
    rw [clean_pp M hp hk,Zero.clean,Zero.mobp hp]
    split <;> norm_num
  | coprime a b _ _ h ha hb =>
    have hx := Zero.over_divisors (f:=Zero.clean M) (by simp [Zero.clean])
      (by simp [Zero.clean]) (fun hh => Zero.clean_mul M hh) h
    rw [sumOver,hx,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb

theorem mertens (M X : ℕ) : |harmonicSum (Zero.clean M) X| ≤ 2 :=
  bounded_sum _ (clean_small M) (over_clean M) _

#print axioms clean_pp
#print axioms over_clean
#print axioms mertens

end ZwsAudit.Pivot
end
