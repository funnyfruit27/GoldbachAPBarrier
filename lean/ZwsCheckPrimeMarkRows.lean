import ZwsCheckPrimeMarkNext
import ZwsCheckZeroSlope
import ZwsCheckSieveSplit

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

def semis (r a b : ℕ) := (samples a b).image (fun s => r*s)
def semiWeight (r x : ℕ) : ℝ := log (x/r:ℕ)

lemma semi_ap_identity (hr : Nat.Prime r) (hb : r*b ≤ n) (a q : ℕ) :
    AP n (semis r a b) (semiWeight r) q =
      ∑ s ∈ (samples a b).filter (fun s => r*s ≡ n [MOD q]), log s := by
  have hh : (semis r a b).filter (fun p => q ∣ n-p) =
      ((samples a b).filter (fun s => r*s ≡ n [MOD q])).image (fun s => r*s) := by
    rw [semis,filter_image]
    refine congrArg _ (filter_congr ?_)
    intro s hs
    have hv := Nat.mul_le_mul_left r (mem_Ioc.mp (mem_filter.mp hs).1).2
    exact (Nat.modEq_iff_dvd' (hv.trans hb)).symm
  rw [AP,hh,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr.pos h)]
  exact sum_congr rfl fun s _ => by rw [semiWeight,Nat.mul_div_cancel_left _ hr.pos]

lemma semi_ap (hg : GoodTheta C) (hc : 0 ≤ C) (hl : 1 ≤ log n)
    (hr : Nat.Prime r) (ha : 2 ≤ a) (hab : a ≤ b) (hb : r*b ≤ n)
    (hq : 1 ≤ q) (hs : q < r) (hf : q ≤ a) :
    |AP n (semis r a b) (semiWeight r) q -
      ((Ioc a b).card:ℝ) * localMass n q| ≤ 2*C*apErr n := by
  have hq0 := hr.coprime_iff_not_dvd.mpr fun hh => hs.not_ge (Nat.le_of_dvd hq hh)
  have hb0 : b ≤ n := (Nat.le_mul_of_pos_left b hr.pos).trans hb
  rw [semi_ap_identity hr hb,localMass]
  split
  next h =>
    obtain ⟨c,hc1,ht⟩ := Zero.solve h.symm hq0.symm
    have hi : (samples a b).filter (fun s => r*s ≡ n [MOD q]) = seqSet a b c q := by
      ext s
      simp only [samples,seqSet,mem_filter,ht,and_assoc]
    rw [hi,← div_eq_mul_inv]
    exact seq_bound hg hl ha hab hb0 hq (hf.trans (hab.trans hb0)) hc1
  next h =>
    rw [sum_eq_zero, mul_zero, sub_zero, abs_zero]
    · unfold apErr
      positivity
    intro s hm
    obtain ⟨hs1,hs2⟩ := mem_filter.mp hm
    obtain ⟨hh,hp⟩ := mem_filter.mp hs1
    have hj := hp.coprime_iff_not_dvd.mpr fun ht =>
      (hf.trans_lt (mem_Ioc.mp hh).1).not_ge (Nat.le_of_dvd hq ht)
    exact (h (show n.gcd q = 1 by rw [← hs2.gcd_eq];exact hq0.mul_left hj)).elim

#print axioms semi_ap_identity
#print axioms semi_ap

end ZwsAudit.PrimeMark
end
