import ZwsCheckPrimeMarkFifth
import ZwsCheckPrimeMarkMain

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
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

def residual5 (n l j a b : ℕ) :=
  ∑ p ∈ kept n (roughLevel l) j a b, weight5 n (lowAt n l) (highAt n l) p

lemma aggregate (z0 : PairRange n Y D E) (hu : 4*Y < standard n)
    (hw : Piece n a b) (i j : ℕ) :
    ∑ p ∈ kept n i j a b, weight5 n Y D p ≤ multiTotal n i j a b Y D +
      edgeAt n Y (kept n i j a b) +
      2 * ∑ p ∈ kept n i j a b, spike n D E p * log n ^ 2 := by
  rw [multiTotal,edgeAt,sum_filter,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun p hp => split_cost z0 hu (show node n i p from node_at hw hp false)

theorem lower5 (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      ∀ a b, Piece n a b →
        opportunity n a b + residual5 n l j a b - ε * capacityAt n ≤ exactPairs n a b := by
  have hd : 0 < ε/4 := by positivity
  filter_upwards [multi_payment g hd,low_fee hd,peak_fee hd,eventually_ge_atTop 3]
    with l hl h1 h2 hl0
  filter_upwards [hl] with j hj
  filter_upwards [hj,h1,h2,cut_ge_nat (lateLevel l) 4,eventually_ge_atTop 4096]
    with n ha hb hc hz hn ev a b hw
  have hk : 6 ≤ firstLevel l := by unfold firstLevel;omega
  have hu : firstLevel l + 2 ≤ lateLevel l := by unfold firstLevel lateLevel;omega
  have hi : 6 ≤ lateLevel l := by omega
  have hg : PairRange n (lowAt n l) (highAt n l) (cut n (firstLevel l)) :=
    comfortable hk hu hn hz
  have hm := aggregate hg (steep hk hg.size) hw (roughLevel l) j
  have hh (p : ℕ) (hp : p ∈ kept n (roughLevel l) j a b) :
      Twins.both n (cut n (roughLevel l)) p := both_here (mem_filter.mp hp).1
  have ht := hb ev _ hh
  have hx := hc ev _ hh
  have hY : rangeAt n (lateLevel l) (highAt n l) := wide_ok (by omega) (by omega)
  have hy := (abs_le.mp (ha ev a b hw _ (lowAt n l) hY.1 hY.2)).1
  unfold residual5
  change edgeAt n (lowAt n l) _ ≤ _ at ht
  linarith only [ht,hm,hx,hy]

theorem demand5 (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      centralMass n ≤ ZwsAudit.threshold n →
      (1/4-ε) * capacityAt n ≤ -residual5 n l j (start n) (stop n) := by
  have hd : 0 < ε/3 := by positivity
  filter_upwards [lower5 g hd] with l hl
  filter_upwards [hl] with j hj
  filter_upwards [hj,full_size hd,mass_decays hd,eventually_ge_atTop 2]
    with n hb ha hm hn ev hx
  have hu := hb ev _ _ (full n)
  rw [total_pair (by omega : 1 ≤ n)] at hu
  have hv := (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n (α:=ℝ))).trans (hm ev).le
  linarith only [hu,hv,ha ev]

#print axioms aggregate
#print axioms lower5
#print axioms demand5

end ZwsAudit.PrimeMark
end
