import ZwsCheckPivotCoeff

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Pivot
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

lemma stable_ray (M Q : ℕ) (ha : 1 ≤ a) :
    Tune.stable 0 Q (ray (Zero.clean M) a) (2/(a:ℝ)) := by
  intro j _ _
  rw [show Ioc 0 j = Icc 1 j by ext;rw [mem_Ioc,mem_Icc];omega]
  exact ray_cost M j ha

theorem ray_estimate (hq : Q ≤ n) (ha : 1 ≤ a) (z : ℕ) (b : Bool) :
    |columnAt (coefAt z b) Q a| ≤ 4 * gainAt n b / a := by
  cases b
  · have hh : coefAt z false = Zero.clean (Crown.screen z) := by
      funext d
      simp [coefAt,gainAt]
    rw [hh]
    refine (ray_cost _ _ ha).trans ?_
    exact div_le_div_of_nonneg_right (by norm_num [gainAt]) (Nat.cast_nonneg _)
  have h1 := Tune.ascending hq (by positivity) (stable_ray (Crown.screen z) Q ha)
    Q (Nat.zero_le _) le_rfl
  rw [show Ioc 0 Q = Icc 1 Q by ext;rw [mem_Ioc,mem_Icc];omega] at h1
  have ht : columnAt (coefAt z true) Q a =
      ∑ d ∈ Icc 1 Q, ray (Zero.clean (Crown.screen z)) a d * log (id d) := by
    refine sum_congr rfl fun d _ => ?_
    simp only [ray,coefAt,gainAt,ite_true,id_eq]
    split <;> ring
  rw [ht]
  exact h1.trans_eq (by simp only [gainAt,ite_true];ring)

lemma ray_zero (ha : a ∈ Icc 1 Q) (b : Bool) (h : a ∉ words z Q) :
    columnAt (coefAt z b) Q a = 0 := by
  refine sum_eq_zero fun d _ => ?_
  unfold ray
  split
  · rename_i hv
    have hx : coefAt z b d = 0 := by
      by_contra hz
      obtain ⟨h1,h2⟩ := coef_pos b hz
      exact h (mem_filter.mpr ⟨ha,h1.squarefree_of_dvd hv,
        fun p hp ht => h2 p hp (dvd_trans ht hv)⟩)
    rw [hx,zero_div]
  rfl

#print axioms stable_ray
#print axioms ray_estimate
#print axioms ray_zero

end ZwsAudit.Pivot
end
