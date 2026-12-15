import ZwsCheckPrimeMarkWeightedRow
import ZwsCheckPrimeMarkFaintPrice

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

def scarce (n i v l r : ℕ) := (crop n r (cut n i)).filter fun p =>
  (marked (cut n v) (n-p)).card < l

def loose (n i v l : ℕ) (U : Finset ℕ) := U.biUnion (scarce n i v l)

lemma enabled (n i v m : ℕ) (hm : 0 < m) :
    (zone n i v).filter (· ∣ m) ⊆ marked (cut n v) m := by
  intro q hq
  obtain ⟨ha,hb⟩ := mem_filter.mp hq
  obtain ⟨hc,hd⟩ := mem_upper.mp (mem_sdiff.mp ha).1
  exact (small_mem hm).mpr ⟨hd,hb,hc⟩

lemma knock_count (T : ℝ) (V : Finset ℕ) (m : ℕ) :
    knock T V m = T^(V.filter (· ∣ m)).card := by
  rw [knock,← Finset.prod_filter,prod_const]

lemma enabled_weight (hm : 0 < m) (hc : (marked (cut n v) m).card < l) (i : ℕ) :
    1 ≤ (4:ℝ)^l * knock (1/4) (zone n i v) m := by
  rw [knock_count,one_div,inv_pow,← div_eq_mul_inv,one_le_div (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) ((card_le_card (enabled n i v m hm)).trans hc.le)

lemma crop_size (hr : Nat.Prime r) (hb : 32*r^2 ≤ n)
    (hp : p ∈ crop n r z) :
    p < n ∧ log n ≤ 4*semiWeight r p := by
  obtain ⟨hm,_,s,hs,hu,rfl⟩ := crop_info hr hb hp
  have hv : r*s < n ∧ n ≤ 4*(r*s) := by
    have ht := mem_Ioc.mp hm
    unfold start stop at ht
    omega
  have hx : n ≤ 2^2*s^2 := hv.2.trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right s hu.le).trans_eq (sq s).symm))
  have ht := log_order hx
  dsimp only at ht
  have h2 := log_order hs.two_le
  dsimp only at h2
  have hs' := hs.pos
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at ht
  push_cast at ht h2
  rw [semiWeight,Nat.mul_div_cancel_left _ hr.pos]
  exact ⟨hv.1,by linarith only [ht,h2]⟩

lemma scarce_each (hr : Nat.Prime r) (hb : 32*r^2 ≤ n) (i v l : ℕ) :
    (scarce n i v l r).card * log n^2 ≤
      4*4^l*log n*softened n r (start n/r) (stop n/r) i v := by
  have hh : 0 ≤ log n := log_nn n
  rw [scarce,← nsmul_eq_mul,← sum_const,sum_filter,softened,smoothCount,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hs : 0 ≤ semiWeight r p := log_nn _
  have ht : 0 ≤ knock (1/4) (zone n i v) (n-p) := by rw [knock_count];positivity
  split
  · rename_i ha
    have hc := crop_size hr hb hp
    have he := enabled_weight (Nat.sub_pos_of_lt hc.1) ha i
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hh hs),
      mul_le_mul_of_nonneg_left hc.2 hh]
  positivity

#print axioms enabled
#print axioms knock_count
#print axioms enabled_weight
#print axioms crop_size
#print axioms scarce_each

end ZwsAudit.PrimeMark
end
