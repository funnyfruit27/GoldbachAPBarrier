import ZwsCheckPrimeMarkPolarCore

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
def polarGate (n D E p : ℕ) := polarR n D E p * survivor (sweepDepth n) (tunedCut n) p

lemma polar_prime (hd : D ∈ Icc 1 (8*standard n)) (hp : p.Prime)
    (hl : 1 ≤ log p) (hq : 8*standard n < p) (E : ℕ) : polarR n D E p = 0 := by
  have ht : ¬ onEdge (standard n) D p := by
    rintro ⟨d,h,hh⟩
    obtain ⟨hx,hy⟩ := mem_Ioc.mp h
    have hu := (mem_Icc.mp hd).1
    rcases (Nat.dvd_prime hp).mp hh with h1|h1 <;> omega
  rw [polar_lapse hl,lean_ratio hl,lean_ratio hl,full_profile,
    away_profile (mem_Icc.mp hd).2 ht,sub_self,mul_zero,zero_mul]

lemma polar_price (hn : 4096 ≤ n) (hz : 1 ≤ tunedCut n) (hc : logPrices n)
    (hp : 0 < p) (ht : p ≤ n) (hl : 1 ≤ log p) (hd : D ≤ 8*standard n) (he : E ≤ D) :
    |polarGate n D E p| ≤ 8 * log n ^ 9 * τ p^3 := by
  have hq := (standard_upper hn).1
  have ha := ratio_price hc hp hq
  have hb := ratio_price hc hp (hd.trans hq)
  have hf := ratio_price hc hp (he.trans (hd.trans hq))
  have hh := (abs_sub (leanRatio (standard n) (8*standard n) p)
    (leanRatio (standard n) D p)).trans (add_le_add ha hb)
  rw [polarGate,polar_lapse hl,abs_mul,abs_mul,abs_mul,abs_of_nonneg (log_nn p)]
  have h1 := mul_le_mul (log_order ht) hh (abs_nonneg _) (log_nn _)
  have h2 := mul_le_mul h1 hf (abs_nonneg _) (mul_nonneg (log_nn _)
    ((abs_nonneg _).trans hh))
  refine (mul_le_mul h2 (binomial_cap hp hz _) (abs_nonneg _)
    ((mul_nonneg (mul_nonneg (log_nn _) (abs_nonneg _)) (abs_nonneg _)).trans h2)).trans_eq ?_
  ring

def polarGatePair (n D E H F p : ℕ) := polarGate n D E p * polarGate n H F (n-p)
def polarGateSum (n D E H F : ℕ) := ∑ p ∈ centralZone n, polarGatePair n D E H F p

lemma polar_exact (hp : p ∈ twinSet n) (D E H F : ℕ) :
    polarGatePair n D E H F p = polarR n D E p * polarR n H F (n-p) := by
  obtain ⟨h1,h2,h3,h4⟩ := twin_in hp
  have hh := (mem_filter.mp (mem_filter.mp hp).1).2
  obtain ⟨ha,hb⟩ := max_le_iff.mp hh
  rw [polarGatePair,polarGate,polarGate,binomial_small h1 ha,
    binomial_small (Nat.sub_pos_of_lt h2) hb,ite_eq_left h3,ite_eq_left h4,mul_one,mul_one]

lemma polar_difference (n D E H F : ℕ) :
    polarGateSum n D E H F - polarBill n D E H F =
      ∑ p ∈ centralZone n \ twinSet n, polarGatePair n D E H F p := by
  rw [polarGateSum,polarBill,joint,
    ← sum_sdiff (zone_sub n)]
  rw [sum_congr rfl (fun p (hp : p ∈ twinSet n) => polar_exact hp D E H F),add_sub_cancel_right]

lemma polar_missing (hn : 4096 ≤ n) (hd : D ∈ Icc 1 (8*standard n))
    (hh : H ∈ Icc 1 (8*standard n)) (hp : p ∈ centralZone n \ twinSet n)
    (hv : polarGatePair n D E H F p ≠ 0) (hl : peak n p ≤ sweepDepth n) :
    p ∈ droppedZone n := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  obtain ⟨hx,hy,hq,hs,hm,ht⟩ := zone_info hn ha
  obtain ⟨h1,h2⟩ := max_le_iff.mp hl
  rw [polarGatePair,polarGate,polarGate,binomial_small hx h1,
    binomial_small (Nat.sub_pos_of_lt hy) h2] at hv
  have hr : beyond (tunedCut n) p := by
    by_contra h
    simp [h] at hv
  have hu : beyond (tunedCut n) (n-p) := by
    by_contra h
    simp [h] at hv
  have hr' : ¬ p.Prime := fun h => hv (by simp [polar_prime hd h hm hq])
  have hu' : ¬ (n-p).Prime := fun h => hv (by simp [polar_prime hh h ht hs])
  refine mem_sdiff.mpr ⟨?_,hb⟩
  simp only [lowPeak,chosen,arena,mem_filter]
  exact ⟨⟨⟨ha,hr',hu'⟩,hx,hy,hr,hu⟩,hl⟩

#print axioms polar_prime
#print axioms polar_price
#print axioms polar_exact
#print axioms polar_difference
#print axioms polar_missing

end ZwsAudit.PrimeMark
end
