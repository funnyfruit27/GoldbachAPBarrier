import ZwsCheckStripGap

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

def rowSum (e X : ℕ) := ∑ s ∈ Icc 1 X, (e:ℝ) * coeff (e*s)

lemma row_eq (he : 1 ≤ e) (X : ℕ) :
    (∑ q ∈ short e 0 X, weight q e) = mob e * rowSum e (X/e) := by
  rw [rowSum,mul_sum]
  symm
  refine sum_bij (fun s _ => s*e) ?_ ?_ ?_ ?_
  · intro s hs
    have hh := mem_Icc.mp hs
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hh.1 he,
      (Nat.le_div_iff_mul_le he).mp hh.2⟩,dvd_mul_left _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right he h
  · intro q hq
    obtain ⟨hx,hd⟩ := mem_filter.mp hq
    exact ⟨q/e,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Ioc.mp hx).1 hd) he,
      Nat.div_le_div_right (mem_Ioc.mp hx).2⟩,Nat.div_mul_cancel hd⟩
  intro s _
  rw [weight,mul_comm s e]
  ring

lemma all_rows (hp : 1 ≤ p) (X : ℕ) :
    factor X p = ∑ e ∈ p.divisors, mob e * rowSum e (X/e) := by
  have h := piece_factor hp (Nat.zero_le X)
  rw [show factor 0 p = 0 by simp [factor,block],sub_zero] at h
  rw [h]
  exact sum_congr rfl fun e he => row_eq (Nat.pos_of_mem_divisors he) X

def extras (e : ℕ) := e.divisors.erase 1

lemma extra_total (hs : Squarefree e) :
    1 + ∑ a ∈ extras e, coeff a = (e:ℝ) * coeff e := by
  have h1 : 1 ∈ e.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hs.ne_zero⟩
  rw [extras,← show coeff 1 = 1 from coeff1,add_sum_erase _ _ h1,total_coeff]
  rw [coeff,sq_mob hs,mul_one_div]

#print axioms all_rows
#print axioms extra_total

end ZwsAudit.Strip
end
