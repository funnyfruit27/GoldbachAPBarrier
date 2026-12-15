import ZwsCheckPrimeMarkRim

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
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

def fare (D Q p : ℕ) := ∑ r ∈ later D Q, ∑ s ∈ later D Q,
  if r*s ∣ p then (1:ℝ) else 0

lemma fare_nn (D Q p : ℕ) : 0 ≤ fare D Q p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

lemma fare_covers (hm : 2 ≤ (located D Q p).card) :
    ((located D Q p).card:ℝ) ≤ fare D Q p := by
  have hx (r : ℕ) (hr : r ∈ located D Q p) :
      1 ≤ ∑ s ∈ later D Q, (if r*s ∣ p then (1:ℝ) else 0) := by
    have ht : 0 < ((located D Q p).erase r).card := by
      rw [card_erase_of_mem hr];omega
    obtain ⟨s,hs⟩ := card_pos.mp ht
    obtain ⟨hne,hh⟩ := mem_erase.mp hs
    obtain ⟨ha,hb⟩ := mem_filter.mp hh
    obtain ⟨hc,hd⟩ := mem_filter.mp hr
    have h1 := ((Nat.coprime_primes (in_later.mp hc).1 (in_later.mp ha).1).mpr hne.symm)
      |>.mul_dvd_of_dvd_of_dvd hd hb
    refine le_trans ?_ (single_le_sum (f:=fun t => if r*t ∣ p then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) ha)
    rw [ite_eq_left h1]
  have h1 := sum_le_sum hx
  simp only [sum_const,nsmul_eq_mul,mul_one] at h1
  exact h1.trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    fun _ _ _ => sum_nonneg fun _ _ => by split <;> norm_num)

theorem rim_loss (hp : 0 < p) (hu : 1 ≤ Q) (hq : Q ≤ D^2) (hb : beyond D p) :
    -plain Q p ≤ fare D Q p * log p := by
  rw [rim_formula hp hu hq hb]
  have hm : ∑ r ∈ located D Q p, (log p - log r) ≤ (located D Q p).card * log p := by
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s:=located D Q p) (fun r _ => sub_le_self (log p) (log_nn r)))
  rcases le_or_gt 2 (located D Q p).card with h|h
  · have hx := mul_le_mul_of_nonneg_right (fare_covers h) (log_nn p)
    linarith only [hm,hx,log_nn p]
  have hx : ((located D Q p).card:ℝ) ≤ 1 := by exact_mod_cast (by omega : (located D Q p).card ≤ 1)
  have hh := mul_le_mul_of_nonneg_right hx (log_nn p)
  linarith only [hm,hh,mul_nonneg (fare_nn D Q p) (log_nn p)]

#print axioms fare_nn
#print axioms fare_covers
#print axioms rim_loss

end ZwsAudit.PrimeMark
end
