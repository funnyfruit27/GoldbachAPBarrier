import ZwsCheckPrimeMarkTrimHarvest
import ZwsCheckSweepLateComp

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

theorem orchard_size (g : Global) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i : ℕ in atTop, ∀ j : ℕ, 6 ≤ j → ∀ᶠ n : ℕ in atTop, Even n →
      δ*2^i*capacityAt n ≤ (orchard n i j).card * log n ^ 2 := by
  obtain ⟨C,hC,h⟩ := gather g
  obtain ⟨D,_,hu⟩ := prune
  refine ⟨C/2,by positivity,?_⟩
  filter_upwards [exp_gain hC (2*D),eventually_ge_atTop 6,h] with i hd hi hx
  intro j hj
  filter_upwards [hu hi hj,hx,eventually_ge_atTop 2] with n h1 h2 hn ev
  linarith only [h1 ev,h2 ev,mul_le_mul_of_nonneg_right hd (capacity_nonneg hn ev)]

lemma orchard_value (hy : 65536 ≤ cut n 6) (hi : 6 ≤ i) (hj : 6 ≤ j)
    (hz : 1 ≤ cut n j) (hl : 2*log 4 ≤ log n)
    (hd : 1 ≤ D) (hu : D ≤ standard n) (hp : p ∈ orchard n i j) :
    log n^2 / 4 ≤ interaction n D false p := by
  have hq : node n i p := node_at (full n) (mem_inter.mp hp).2 false
  have ht := hq.gap
  have hx := (harvest_info hy hi hj hz (mem_inter.mp hp).1).2.2.2.2.1
  have hv : log n/2 ≤ log p := by linarith only [(abs_le.mp ht).2,hl]
  rw [interaction,show atSide false n p=p from rfl,full_plain hq.1 hx (hd.trans hu) le_rfl,
    full_plain hq.1 hx hd hu,← sq]
  exact le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (div_nonneg (log_nn n) (by norm_num)) hv 2)

theorem positive_reserve (g : Global) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i : ℕ in atTop, ∀ j : ℕ, 6 ≤ j → ∀ᶠ n : ℕ in atTop, Even n →
      ∀ D : ℕ, 1 ≤ D → D ≤ standard n →
        δ*2^i*capacityAt n ≤ ∑ p ∈ orchard n i j, interaction n D false p := by
  obtain ⟨C,hC,h⟩ := orchard_size g
  refine ⟨C/4,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 6] with i hx hi
  intro j hj
  filter_upwards [hx j hj,cut_ge_nat 6 65536,cut_ge_nat j 1,
    logNatTop.eventually (eventually_ge_atTop (2*log 4))] with n h1 hy hz hl ev D hd hu
  refine le_trans ?_ (sum_le_sum fun p hp => orchard_value hy hi hj hz hl hd hu hp)
  rw [sum_const,nsmul_eq_mul]
  linarith only [h1 ev]

#print axioms orchard_size
#print axioms orchard_value
#print axioms positive_reserve

end ZwsAudit.PrimeMark
end
