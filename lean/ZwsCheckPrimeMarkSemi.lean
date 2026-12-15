import ZwsCheckPrimeMarkRows
import ZwsCheckSieveFundamental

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

def survivors (n r a b z : ℕ) := sifted n (semis r a b) (head z)

lemma sieve_level (hz : 2 ≤ z) : Sieve.level (log z) 31 = ((z^130:ℕ):ℝ) := by
  have ht : 0 < (z:ℝ) := by exact_mod_cast (by omega : 0 < z)
  rw [Sieve.level,Nat.cast_pow,show log z * (4*(31:ℕ)+6) = ((130:ℕ):ℝ) * log z by
    norm_num; ring,Real.exp_nat_mul,Real.exp_log ht]

theorem semi_sift (hg : GoodTheta C) (hc : 0 ≤ C) (hl : 1 ≤ log n) (ev : Even n)
    (hr : Nat.Prime r) (ha : 2 ≤ a) (hab : a ≤ b) (hb : r*b ≤ n)
    (hz : 2 ≤ z) (hs : z^130 < r) (hf : z^130 ≤ a) :
    ((Ioc a b).card:ℝ) * Sieve.density (localMass n) (head z) / 2 ≤
      (survivors n r a b z).card * log n + ((z^130:ℕ):ℝ) * (2*C*apErr n) := by
  have hlz := Real.log_pos (show (1:ℝ) < z by exact_mod_cast hz)
  have hP : ∀ p ∈ head (z:ℝ), Nat.Prime p ∧ ltSum p ≤ log z := by
    intro p hp
    obtain ⟨hv,ht⟩ := (mem_head (Nat.cast_nonneg _)).mp hp
    exact ⟨ht,Real.log_le_log (by exact_mod_cast ht.pos) hv⟩
  have hd : 0 ≤ Sieve.density (localMass n) (head z) := prod_nonneg fun p h =>
    sub_nonneg.mpr ((mass_bounds ev (hP p h).1).2.1.trans (by norm_num))
  have he := sieve_fundamental (n:=n) (F:=semis r a b)
    (w:=semiWeight r) (y:=((Ioc a b).card:ℝ)) (ε:=2*C*apErr n)
    31 (budget31.trans (by norm_num)) hlz hP ev
    (fun _ _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _) (by unfold apErr; positivity)
    (fun q hq hx => by
      rw [sieve_level hz] at hx
      have hx' := Nat.cast_le (α:=ℝ) |>.mp hx
      exact semi_ap hg hc hl hr ha hab hb hq (hx'.trans_lt hs) (hx'.trans hf))
  rw [sieve_level hz] at he
  have hw : sift n (semis r a b) (head z) (semiWeight r) ≤
      (survivors n r a b z).card * log n := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum ?_
    intro p hp
    obtain ⟨s,hs,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
    rw [semiWeight,Nat.mul_div_cancel_left _ hr.pos]
    exact log_order ((mem_Ioc.mp (mem_filter.mp hs).1).2.trans
      ((Nat.le_mul_of_pos_left _ hr.pos).trans hb))
  have hm := mul_le_mul_of_nonneg_right budget31
    (mul_nonneg (Nat.cast_nonneg (Ioc a b).card) hd)
  linarith only [(abs_le.mp he).1,hm,hw,mul_nonneg (Nat.cast_nonneg (Ioc a b).card) hd]

#print axioms sieve_level
#print axioms semi_sift

end ZwsAudit.PrimeMark
end
