import ZwsCheckAbelResidual

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Abel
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
open ZwsAudit.Pivot hiding Remaining
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma sm_remove (M X : ℕ) (hp : p.Prime) :
    sm M X - sm (M*p) X = columnAt (Zero.clean M) X p := by
  simp only [sm,harmonicSum,columnAt,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  have he : Nat.Coprime d p ↔ ¬p ∣ d := by rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
  simp only [ray,Zero.clean,Nat.coprime_mul_iff_right,he]
  by_cases h : p ∣ d <;> simp [h]

theorem adjust_blocked (hp : p.Prime) (hd : p ∣ M) (X : ℕ) :
    |adjust M X p| ≤ 2 := by
  have h0 : ¬p.Coprime M := fun h => (hp.coprime_iff_not_dvd.mp h) hd
  have hh : Zero.clean M p = 0 := ite_eq_right h0
  rw [adjust,hh,zero_mul,add_zero]
  exact sm_basic _ _

theorem adjust_free (hp : p.Prime) (hd : ¬ p ∣ M) (X : ℕ) :
    |adjust M X p| ≤ 2 / (p:ℝ) := by
  have h : p.Coprime M := hp.coprime_iff_not_dvd.mpr hd
  have hh : Zero.clean M p = -1 := by rw [Zero.clean,ite_eq_left h,Zero.mobp hp]
  rw [adjust,hh,neg_one_mul,← sub_eq_add_neg,sm_remove M _ hp]
  exact ray_cost _ _ hp.pos

lemma adjust_two (hp : p.Prime) (M X : ℕ) : |adjust M X p| ≤ 2 := by
  by_cases h : p ∣ M
  · exact adjust_blocked hp h X
  exact (adjust_free hp h X).trans (div_le_self (by norm_num) (by exact_mod_cast hp.pos))

#print axioms sm_remove
#print axioms adjust_blocked
#print axioms adjust_free
#print axioms adjust_two

end ZwsAudit.Abel
end
