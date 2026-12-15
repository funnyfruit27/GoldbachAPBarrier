import ZwsCheckPrimeMarkDuoGain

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

def centralZone (n : ℕ) := Ioc (start n) (stop n)
def droppedZone (n : ℕ) :=
  lowPeak n (tunedCut n) (sweepDepth n) (start n) (stop n) \ twinSet n

lemma zone_bound (hn : 4096 ≤ n) : 32*standard n ≤ n := by
  have h0 : standard n ^ 4 ≤ n := by rw [std_cut]; exact (Twins.brackets n 2).1
  by_cases hh : 4 ≤ standard n
  · have ht : 32 ≤ standard n ^ 3 :=
      (by decide : (32:ℕ) ≤ 4^3).trans (Nat.pow_le_pow_left hh _)
    exact (Nat.mul_le_mul_right (standard n) ht).trans
      ((pow_succ (standard n) 3).symm.le.trans h0)
  omega

lemma zone_info (hn : 4096 ≤ n) (hp : p ∈ centralZone n) :
    0 < p ∧ p < n ∧ 8*standard n < p ∧ 8*standard n < n-p ∧
      1 ≤ log p ∧ 1 ≤ log (n-p:ℕ) := by
  have hh := zone_bound hn
  rw [centralZone,mem_Ioc,Coupled.start,Coupled.stop] at hp
  have ht : (1:ℝ) ≤ log (4:ℕ) := by
    rw [Nat.cast_ofNat]
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr
      (Real.exp_one_lt_d9.le.trans (by norm_num))
  exact ⟨by omega,by omega,by omega,by omega,ht.trans (log_order (show 4 ≤ p by omega)),
    ht.trans (log_order (show 4 ≤ n-p by omega))⟩

lemma lapse_prime (hd : D ∈ Icc 1 (8*standard n)) (hp : p.Prime)
    (hl : 1 ≤ log p) (hq : 8*standard n < p) : lapseX n D p = 0 := by
  refine lapse_support (mem_Icc.mp hd).2 hl ?_
  rintro ⟨d,h,hh⟩
  obtain ⟨hx,hy⟩ := mem_Ioc.mp h
  have hu := (mem_Icc.mp hd).1
  rcases (Nat.dvd_prime hp).mp hh with h1|h1 <;> omega

lemma zone_low (hp : p ∈ lowPeak n (tunedCut n) (sweepDepth n) (start n) (stop n)) :
    p ∈ centralZone n :=
  (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1

lemma zone_sub (n : ℕ) : twinSet n ⊆ centralZone n :=
  fun _ hp => zone_low (mem_filter.mp hp).1

lemma dropped_sub (n : ℕ) : droppedZone n ⊆ centralZone n :=
  fun _ hp => zone_low (mem_sdiff.mp hp).1

lemma dropped_count (hn : 4096 ≤ n) (hz : 1 ≤ tunedCut n) (hu : tunedCut n ≤ n) :
    ((droppedZone n).card:ℝ) ≤ 2 * ((n:ℝ)/tunedCut n) :=
  moving_dropped hn hz hu (full n) _

#print axioms zone_bound
#print axioms zone_info
#print axioms lapse_prime
#print axioms zone_low
#print axioms zone_sub
#print axioms dropped_sub
#print axioms dropped_count

end ZwsAudit.PrimeMark
end
