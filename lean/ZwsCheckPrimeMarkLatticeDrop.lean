import ZwsCheckPrimeMarkLatticeSupport
import ZwsCheckPrimeMarkLatticeSeven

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

local notation "τ" => Rougher.tau

def gateOver (n p : ℕ) (T : ℝ) := τ p^7 + τ (n-p)^7 +
  (if p ∈ droppedZone n then T^7 else 0)

lemma over_nn (n p : ℕ) (ht : 0 ≤ T) : 0 ≤ gateOver n p T := by
  unfold gateOver
  have := tau_nn p
  have := tau_nn (n-p)
  split <;> positivity

lemma over_small (hn : 4096 ≤ n) (hd : D ∈ Icc 1 (8*standard n))
    (hh : H ∈ Icc 1 (8*standard n)) (hp : p ∈ centralZone n \ twinSet n)
    (hv : gatePair n D H p ≠ 0) (ht : 0 ≤ T) (hu : T ≤ (2:ℝ)^sweepDepth n) :
    T*(τ p^3 * τ (n-p)^3) ≤ gateOver n p T := by
  have hx := tau_nn p
  have hy := tau_nn (n-p)
  unfold gateOver
  rcases le_or_gt T (max (τ p) (τ (n-p))) with h|h
  · exact (seven_large hx hy h).trans (le_add_of_nonneg_right (by split <;> positivity))
  have hm := zone_info hn (mem_sdiff.mp hp).1
  have hl : peak n p ≤ sweepDepth n := by
    by_contra! h1
    exact h.not_ge (hu.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h1.le).trans
      (tau_peak hm.1 hm.2.1)))
  rw [ite_eq_left (gate_missing hn hd hh hp hv hl)]
  exact (seven_short hx hy ht h.le).trans (le_add_of_nonneg_left (by positivity))

lemma over_point (hn : 4096 ≤ n) (hz : 1 ≤ tunedCut n) (hc : logPrices n)
    (hd : D ∈ Icc 1 (8*standard n)) (hh : H ∈ Icc 1 (8*standard n))
    (hp : p ∈ centralZone n \ twinSet n) (ht : 0 ≤ T) (hu : T ≤ (2:ℝ)^sweepDepth n) :
    T * |gatePair n D H p| ≤ 64 * log n ^ 18 * gateOver n p T := by
  by_cases hv : gatePair n D H p = 0
  · rw [hv,abs_zero,mul_zero]
    exact mul_nonneg (by positivity) (over_nn n p ht)
  obtain ⟨h1,h2,_,_,h3,h4⟩ := zone_info hn (mem_sdiff.mp hp).1
  have ha := gate_price hn hz hc h1 h2.le h3 (mem_Icc.mp hd).2
  have hb := gate_price hn hz hc (Nat.sub_pos_of_lt h2) (Nat.sub_le ..) h4 (mem_Icc.mp hh).2
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul ha hb (abs_nonneg _)
    ((abs_nonneg _).trans ha)) ht
  rw [gatePair,abs_mul]
  refine h5.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (over_small hn hd hh hp hv ht hu) (by positivity)))
  apply le_of_eq
  ring

#print axioms over_nn
#print axioms over_small
#print axioms over_point

end ZwsAudit.PrimeMark
end
