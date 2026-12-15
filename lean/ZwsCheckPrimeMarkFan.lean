import ZwsCheckPrimeMarkFlank
import ZwsCheckPrimeMarkThinLaw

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

def cluster (n l j u : ℕ) := retainedSet n (primaryLevel l) j (firstBand n (sideLevel l u))
def inside (n l j u : ℕ) := ∑ p ∈ cluster n l j u, gain n l p
def outside (n l j u : ℕ) := ∑ p ∈ bin n l j \ cluster n l j u, gain n l p
def lineAt (u : ℕ) := firstConst * (2:ℝ)^u + 1/4

lemma cluster_sub (n l j u : ℕ) : cluster n l j u ⊆ bin n l j :=
  inter_subset_right

lemma cut_split (n l j u : ℕ) :
    outside n l j u + inside n l j u = collective n l j :=
  sum_sdiff (cluster_sub n l j u)

lemma inside_value (hl : 4 ≤ l) (hu : u ≤ 15*l) (hj : 6 ≤ j) (hy : 65536 ≤ cut n 6)
    (hz : 1 ≤ cut n j) (hd : 4 ≤ cut n (secondLevel l)) :
    inside n l j u = retainedSum n (primaryLevel l) j (firstBand n (sideLevel l u)) := by
  obtain ⟨h1,h2,_⟩ := range_short hl hd
  exact select_value hy (by unfold primaryLevel;omega) hj hz h1 h2 (first_sub n (side_ge hu))

theorem fan_law (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ j : ℕ, 6 ≤ j → ∀ᶠ n : ℕ in atTop, Even n →
      ∀ u : ℕ, u ≤ 15*l →
        |inside n l j u - firstConst*2^u*capacityAt n| ≤ ε*capacityAt n := by
  obtain ⟨C,hC,h⟩ := thin_law g
  filter_upwards [primary_grows.eventually h,side_decay hC he,eventually_ge_atTop 4]
    with l hi he' hl
  intro j hj
  have ht : ∀ᶠ n : ℕ in atTop, ∀ u ∈ range (15*l+1), Even n →
      |inside n l j u - firstConst*2^u*capacityAt n| ≤ ε*capacityAt n := by
    refine (eventually_all_finset _).mpr fun u hu => ?_
    have h0 : u ≤ 15*l := Nat.le_of_lt_succ (mem_range.mp hu)
    filter_upwards [hi _ (side_ge h0) (side_le l u) j hj,cut_ge_nat 6 65536,
      cut_ge_nat j 1,cut_ge_nat (secondLevel l) 4,eventually_ge_atTop 2]
      with n ha hy hz hd hn ev
    have hb := ha ev
    rw [side_eq h0] at hb
    rw [inside_value hl h0 hj hy hz hd]
    exact hb.trans (mul_le_mul_of_nonneg_right (he' _ h0) (capacity_nonneg hn ev))
  filter_upwards [ht] with n hn ev u hu
  exact hn _ (mem_range.mpr (Nat.lt_succ_of_le hu)) ev

#print axioms cluster_sub
#print axioms cut_split
#print axioms inside_value
#print axioms fan_law

end ZwsAudit.PrimeMark
end
