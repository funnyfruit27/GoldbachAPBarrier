import ZwsCheckStripPrice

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

theorem negative_total (g : Global) :
    ∃ t : ℕ, 20 ≤ t ∧ ∀ i : ℕ, t ≤ i → ∃ s : ℕ, 2 ≤ s ∧ ∀ j : ℕ, s ≤ j →
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
      capacityAt n / 16 ≤ -Twins.total n (adverse n i j) := by
  obtain ⟨t,ht,h⟩ := Twins.shortfall g
  refine ⟨t,ht,?_⟩
  intro i hi
  have hi1 : 4 ≤ i := by omega
  obtain ⟨s,hs,h1⟩ := kept_close hi1 (by norm_num : (0:ℝ) < 1/32)
  refine ⟨s,hs,?_⟩
  intro j hj
  filter_upwards [h i hi,h1 j hj,eventually_ge_atTop 2,cut_large i 0 4]
    with n hf hu hn hz ev hm
  rw [pow_zero,mul_one] at hz
  have ha := (abs_le.mp (hu ev _ _ (full n))).1
  have hb := trim_charge hi1 hn ev (by exact_mod_cast hz) j
  linarith only [ha,hb,hf ev hm]

def portion (i : ℕ) := 1 / (16*tariff i)

lemma portion_pos (i : ℕ) : 0 < portion i := by
  have := tariff_pos i
  unfold portion
  positivity

lemma adverse_count (hn : 4096 ≤ n) (hl : 1 ≤ log n)
    (h : capacityAt n / 16 ≤ -Twins.total n (adverse n i j)) :
    portion i * capacityAt n / log n ^ 2 ≤ (adverse n i j).card := by
  have h1 : -Twins.total n (adverse n i j) ≤ (adverse n i j).card * (tariff i * log n ^ 2) := by
    rw [Twins.total,← sum_neg_distrib,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => (neg_le_abs _).trans ?_
    exact at_most hn hl (full n) (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have h2 := zero_lt_one.trans_le hl
  have h3 := tariff_pos i
  rw [portion]
  field_simp
  linarith only [h,h1]

#print axioms negative_total
#print axioms portion_pos
#print axioms adverse_count

end ZwsAudit.Strip
end
