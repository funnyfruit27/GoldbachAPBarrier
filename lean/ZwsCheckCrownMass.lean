import ZwsCheckCrownMoment

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Crown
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

def volume (i : ℕ) := 26 * (stretch i) ^ 2

lemma volume_pos (i : ℕ) : 0 < volume i := by
  have := stretch_pos i
  unfold volume
  positivity

lemma common_size (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ border n i) (j : ℕ) :
    (common n i j).card * log n ^ 2 ≤ volume i * capacityAt n := by
  have h1 := discount hn ev hz (border_mature hz) (U:=common n i j) (fun _ hp => avoids hp)
      (by decide : 1 ≤ 1) (by simpa using (show 1 ≤ n by omega))
  simp only [one_dvd,filter_true,Nat.cast_one,div_one] at h1
  have ht := capacity_nonneg hn ev
  have hu := border_ratio (show 1 ≤ n by omega) hz
  have hx := pow_le_pow_left₀ (div_nonneg (log_nn _) (log_nn _)) hu 2
  refine (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (show 0 ≤ 26 * capacityAt n by positivity)
    |>.trans_eq (show 26*capacityAt n*(2*degree i)^2 = volume i * capacityAt n by
      unfold volume stretch; ring))
  rw [Twins.scale,capacityAt,div_pow]
  exact le_of_eq (by ring)

def slopeAt (i : ℕ) := 1/(16 * volume i)

lemma slope_pos (i : ℕ) : 0 < slopeAt i := by
  have := volume_pos i
  unfold slopeAt
  positivity

def strong (n i j : ℕ) :=
  (common n i j).filter fun p => plain (standard n) p < -(slopeAt i * log n)

lemma weak_charge (hp : p ∈ common n i j \ strong n i j) :
    -modelValue n p ≤ slopeAt i * log n ^ 2 := by
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hp
  have hh : -plain (standard n) p ≤ slopeAt i * log n := by
    apply neg_le.mp
    exact le_of_not_gt fun t => hb (mem_filter.mpr ⟨ha,t⟩)
  have hc := slope_pos i
  have hl := log_nn n
  rw [modelValue,← neg_mul,sq,← mul_assoc]
  exact mul_le_mul hh (log_order (Nat.sub_le n p)) (log_nn _) (by positivity)

#print axioms common_size
#print axioms weak_charge

end ZwsAudit.Crown
end
