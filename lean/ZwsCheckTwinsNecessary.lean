import ZwsCheckTwinsForce

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def fraction (i : ℕ) := 1 / (8 * tariff i)

lemma fraction_pos (i : ℕ) : 0 < fraction i :=
  div_pos zero_lt_one (mul_pos (by norm_num) (tariff_pos _))

lemma necessary_at (hn : 4096 ≤ n) (hl : 1 ≤ log n)
    (h : capacityAt n / 8 ≤ -total n (refined n i (start n) (stop n))) :
    fraction i * capacityAt n / log n ^ 2 ≤ (weak n i).card := by
  have hx := h.trans (weak_dominates n i)
  have h1 : -total n (weak n i) ≤ (weak n i).card * (tariff i * log n ^ 2) := by
    rw [total,← sum_neg_distrib,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => (neg_le_abs _).trans ?_
    exact at_most hn hl (full n) (mem_filter.mp (mem_filter.mp hp).1).1
  have h2 := zero_lt_one.trans_le hl
  have h3 := tariff_pos i
  rw [fraction]
  field_simp
  linarith only [hx,h1]

theorem necessary (g : Global) :
    ∃ t : ℕ, 20 ≤ t ∧ ∀ i : ℕ, t ≤ i → ∀ᶠ n : ℕ in atTop,
      Even n → centralMass n ≤ ZwsAudit.threshold n →
      fraction i * capacityAt n / log n ^ 2 ≤ (weak n i).card := by
  obtain ⟨t,ht,h⟩ := shortfall g
  refine ⟨t,ht,?_⟩
  intro i hi
  filter_upwards [h i hi,eventually_ge_atTop 4096,logNatTop.eventually (eventually_ge_atTop 1)]
    with n hh hn hl ev hm
  exact necessary_at hn hl (hh ev hm)

theorem check_weak (hn : 4096 ≤ n) (hp : p ∈ weak n i) :
    p ∈ Ioc (start n) (stop n) ∧
    1 < p ∧ 1 < n-p ∧ p < n ∧ ¬p.Prime ∧ ¬(n-p).Prime ∧ Squarefree p ∧ Squarefree (n-p) ∧
    beyond (cut n i) p ∧ beyond (cut n i) (n-p) ∧ peak n p ≤ (i+2)*1027 ∧
    profile (standard n) p < 0 ∧
    ∃ r : ℕ, r.Prime ∧ cut n i < r ∧ r ≤ 8 * standard n ∧ r ∣ p := by
  obtain ⟨ha,hv⟩ := mem_filter.mp hp
  obtain ⟨hb,hc,hd⟩ := mem_filter.mp ha
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := check_modest hn (full n) hb
  obtain ⟨r,hr,hx,hy⟩ := Rougher.prime_divisor (standard_scale hn).lower hv
  have hm := (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
  exact ⟨hm,h1,h2,h3,h4,h5,hc,hd,h6,h7,h8,hv,r,hr,h6 r hr hy,hx,hy⟩

#print axioms fraction_pos
#print axioms necessary_at
#print axioms necessary
#print axioms check_weak

end ZwsAudit.Twins
end
