import ZwsCheckStripSparse

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def kept (n i j a b : ℕ) :=
  (refined n i a b).filter (fun p => separated (standard n) (cut n j) p)

lemma both_here (hp : p ∈ refined n i a b) : Twins.both n (cut n i) p :=
  (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2

lemma kept_price (hi : 4 ≤ i) (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ cut n i) :
    (kept n i j a b).card * log n ^ 2 ≤ room i * capacityAt n :=
  sample_price hi hn ev hz fun _ hp => both_here (mem_filter.mp hp).1

lemma remaining_cost (hn : 4096 ≤ n) (hl : 1 ≤ log n) (hw : Piece n a b)
    (h : (fringe (standard n) (cut n j) (refined n i a b)).card * log n ^ 2 ≤
      ε / tariff i * capacityAt n) :
    |Twins.total n (refined n i a b) - Twins.total n (kept n i j a b)| ≤ ε * capacityAt n := by
  have hs : refined n i a b \ kept n i j a b =
      fringe (standard n) (cut n j) (refined n i a b) := by
    ext q
    simp only [kept,Finset.mem_sdiff,fringe,mem_filter]
    tauto
  refine (shave (show kept n i j a b ⊆ refined n i a b from filter_subset ..) n).trans ?_
  rw [hs]
  refine (sum_le_sum fun _ hp =>
    at_most hn hl hw (mem_filter.mp (mem_filter.mp hp).1).1).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have ht := tariff_pos i
  have hx := mul_le_mul_of_nonneg_left h ht.le
  rw [← mul_assoc (tariff i) (ε / tariff i),mul_div_cancel₀ _ ht.ne'] at hx
  rw [mul_left_comm]
  exact hx

theorem kept_close (hi : 4 ≤ i) (he : 0 < ε) :
    ∃ t : ℕ, 2 ≤ t ∧ ∀ j : ℕ, t ≤ j → ∀ᶠ n : ℕ in atTop, Even n →
      ∀ a b, Piece n a b →
      |Twins.total n (refined n i a b) - Twins.total n (kept n i j a b)| ≤ ε * capacityAt n := by
  obtain ⟨t,ht,h⟩ := fringe_small hi (div_pos he (tariff_pos i))
  refine ⟨t,ht,?_⟩
  intro j hj
  filter_upwards [h j hj,eventually_ge_atTop 4096,logNatTop.eventually (eventually_ge_atTop 1)]
    with n h1 hn hl ev a b hw
  exact remaining_cost hn hl hw
    (h1 ev _ (fun _ hp => both_here hp) (fun _ hp => (mem_filter.mp hp).2.1))

#print axioms kept_price
#print axioms kept_close

end ZwsAudit.Strip
end
