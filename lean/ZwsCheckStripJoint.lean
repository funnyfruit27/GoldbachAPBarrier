import ZwsCheckStripSigned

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

def structured (n i j p : ℕ) : Prop :=
  p ∈ Ioc (start n) (stop n) ∧ 1 < p ∧ 1 < n-p ∧ p < n ∧ ¬p.Prime ∧ ¬(n-p).Prime ∧
  Squarefree p ∧ Squarefree (n-p) ∧ beyond (cut n i) p ∧ beyond (cut n i) (n-p) ∧
  Twins.peak n p ≤ (i+2)*1027 ∧ separated (standard n) (cut n j) p ∧
  plain (standard n) p < -(floorLoss i * log n) ∧ jumps (standard n) (cut n j) p

def possible (n i j : ℕ) :=
  (Ioc (start n) (stop n)).filter (fun p => structured n i j p)

theorem check_adverse (i j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ adverse n i j,
      structured n i j p ∧ profile (standard n) p < -(2*floorLoss i * log n) := by
  filter_upwards [eventually_ge_atTop 4096,cut_large j 0 1,typical i j (floorLoss_pos i),
    logNatTop.eventually (eventually_ge_atTop 1)] with n hn hz hh hl p hp
  obtain ⟨hv,hw⟩ := mem_filter.mp hp
  obtain ⟨hm,hg⟩ := mem_filter.mp hv
  obtain ⟨hu,hs,ht⟩ := mem_filter.mp hm
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := check_modest hn (full n) hu
  have hx := (mem_filter.mp (mem_filter.mp (mem_filter.mp hu).1).1).1
  have ha := (abs_le.mp (hh _ _ p hv)).1
  have hb : plain (standard n) p < -(floorLoss i * log n) := by linarith only [ha,hw]
  have hc := floorLoss_pos i
  have hd := zero_lt_one.trans_le hl
  have he := hb.trans (neg_neg_of_pos (mul_pos hc hd))
  rw [pow_zero,mul_one] at hz
  exact ⟨⟨hx,h1,h2,h3,h4,h5,hs,ht,h6,h7,h8,hg,hb,
    crossing (standard_upper hn).2 (by exact_mod_cast hz) (by omega) hs hg he⟩,hw⟩

theorem force (g : Global) :
    ∃ t : ℕ, 20 ≤ t ∧ ∀ i : ℕ, t ≤ i → ∃ s : ℕ, 2 ≤ s ∧ ∀ j : ℕ, s ≤ j →
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
      portion i * capacityAt n / log n ^ 2 ≤ (adverse n i j).card ∧
      adverse n i j ⊆ possible n i j := by
  obtain ⟨t,ht,h⟩ := negative_total g
  refine ⟨t,ht,?_⟩
  intro i hi
  obtain ⟨s,hs,hh⟩ := h i hi
  refine ⟨s,hs,?_⟩
  intro j hj
  filter_upwards [hh j hj,check_adverse i j,eventually_ge_atTop 4096,
    logNatTop.eventually (eventually_ge_atTop 1)] with n ha hb hn hl ev hm
  exact ⟨adverse_count hn hl (ha ev hm),
    fun p hp => mem_filter.mpr ⟨(hb p hp).1.1,(hb p hp).1⟩⟩

#print axioms check_adverse
#print axioms force

end ZwsAudit.Strip
end
