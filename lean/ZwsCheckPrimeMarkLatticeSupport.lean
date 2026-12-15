import ZwsCheckPrimeMarkLatticePrice
import ZwsCheckPrimeMarkLatticeGeo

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

def gatePair (n D H p : ℕ) := gateValue n D p * gateValue n H (n-p)
def gateBill (n D H : ℕ) := ∑ p ∈ centralZone n, gatePair n D H p

lemma gate_exact (hp : p ∈ twinSet n) (D H : ℕ) :
    gatePair n D H p = lapseX n D p * lapseX n H (n-p) := by
  obtain ⟨h1,h2,h3,h4⟩ := twin_in hp
  have hh := (mem_filter.mp (mem_filter.mp hp).1).2
  obtain ⟨ha,hb⟩ := max_le_iff.mp hh
  rw [gatePair,gateValue,gateValue,binomial_small h1 ha,
    binomial_small (Nat.sub_pos_of_lt h2) hb,ite_eq_left h3,ite_eq_left h4,mul_one,mul_one]

lemma gate_difference (hn : 4096 ≤ n) (hd : D ≤ 8*standard n) (hh : H ≤ 8*standard n) :
    gateBill n D H - duoBill n D H =
      ∑ p ∈ centralZone n \ twinSet n, gatePair n D H p := by
  rw [gateBill,duoBill,← joint_reduce hn hd hh,joint,
    ← sum_sdiff (zone_sub n)]
  rw [sum_congr rfl (fun p (hp : p ∈ twinSet n) => gate_exact hp D H),add_sub_cancel_right]

lemma gate_missing (hn : 4096 ≤ n) (hd : D ∈ Icc 1 (8*standard n))
    (hh : H ∈ Icc 1 (8*standard n)) (hp : p ∈ centralZone n \ twinSet n)
    (hv : gatePair n D H p ≠ 0) (hl : peak n p ≤ sweepDepth n) :
    p ∈ droppedZone n := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  obtain ⟨hx,hy,hq,hs,hm,ht⟩ := zone_info hn ha
  obtain ⟨h1,h2⟩ := max_le_iff.mp hl
  rw [gatePair,gateValue,gateValue,binomial_small hx h1,
    binomial_small (Nat.sub_pos_of_lt hy) h2] at hv
  have hr : beyond (tunedCut n) p := by
    by_contra h
    simp [h] at hv
  have hu : beyond (tunedCut n) (n-p) := by
    by_contra h
    simp [h] at hv
  have hr' : ¬ p.Prime := fun h => hv (by simp [lapse_prime hd h hm hq])
  have hu' : ¬ (n-p).Prime := fun h => hv (by simp [lapse_prime hh h ht hs])
  refine mem_sdiff.mpr ⟨?_,hb⟩
  simp only [lowPeak,chosen,arena,mem_filter]
  exact ⟨⟨⟨ha,hr',hu'⟩,hx,hy,hr,hu⟩,hl⟩

#print axioms gate_exact
#print axioms gate_difference
#print axioms gate_missing

end ZwsAudit.PrimeMark
end
