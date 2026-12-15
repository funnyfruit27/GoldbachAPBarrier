import ZwsCheckPrimeMarkRichOrchard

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

def filled (n l p : ℕ) := (rightLabel n l (quota l) p).card = quota l
def richLow (n l j : ℕ) := (shortGroup n l j).filter (filled n l)
def richHigh (n l j : ℕ) := (highGroup n l j).filter (filled n l)
def richIncome (n l j : ℕ) := ∑ p ∈ richLow n l j, gain n l p
def richDebt (n l j : ℕ) := -∑ p ∈ richHigh n l j, gain n l p

lemma ready_sub (hy : 65536 ≤ cut n 6) (hl : 4 ≤ l) (j : ℕ) :
    readySet n l j ⊆ richLow n l j :=
  fun _ hp => mem_filter.mpr ⟨contained hy hl j (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

theorem filled_positive (g : Global) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ l : ℕ in atTop, ∀ j : ℕ, 6 ≤ j →
      ∀ᶠ n : ℕ in atTop, Even n → c*2^primaryLevel l*capacityAt n ≤ richIncome n l j := by
  obtain ⟨C,hC,h⟩ := compact_loss
  obtain ⟨c,hc,hr⟩ := sparse_lower g
  refine ⟨c/8,by positivity,?_⟩
  filter_upwards [hr,eventually_ge_atTop 4,exp_gain hc (8*C)] with l h1 hl he
  intro j hj
  filter_upwards [h1 j hj,h l hl,cut_ge_nat 6 65536,cut_ge_nat j 1,cut_ge_nat (secondLevel l) 4,
    logNatTop.eventually (eventually_ge_atTop (2*log 4)),eventually_ge_atTop 2]
    with n ha hb hy hz hd ht hn ev
  have hx := ready_sub hy hl j
  obtain ⟨hD,hQ,_⟩ := range_short hl hd
  have hi : 6 ≤ primaryLevel l := by unfold primaryLevel;omega
  have hv : (readySet n l j).card * (log n^2/4) ≤ ∑ p ∈ readySet n l j, gain n l p := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun p hp => orchard_value hy hi hj hz ht hD hQ (mem_filter.mp hp).1
  have hh := sum_sdiff (f:=gain n l) hx
  have hf : C/2^l ≤ c/8 := by
    rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^l)]
    linarith only [he]
  have hs := (hb ev j (richLow n l j \ readySet n l j)
    (sdiff_subset.trans (filter_subset ..))).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf (by positivity)) (capacity_nonneg hn ev))
  unfold richIncome
  linarith only [ha ev,hv,hh,hs]

#print axioms ready_sub
#print axioms filled_positive

end ZwsAudit.PrimeMark
end
