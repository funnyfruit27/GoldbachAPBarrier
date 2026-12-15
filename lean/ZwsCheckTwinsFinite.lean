import ZwsCheckTwinsIntake

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket}

theorem relative (hh : shallow Q A) (h : Edges n a b Q L T) :
    |errorAt n a b - approximationAt n a b Q A| ≤ charges n Q L T := by
  rw [charges]
  refine (abs_sub_le _ (bothAt n a b Q 1 1) _).trans (add_le_add h.center ?_)
  rw [abs_sub_comm,off_main hh.1,two_mul]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add
    (on_edge hh h ?_) (on_edge hh h ?_))) (at_corner hh h))
  · intro S hs
    rw [matrix_abs,show modulus ∅ = 1 by simp [modulus]]
    exact h.right _ (Icc_subset_Icc_right (root_le _) (hh.2.2 _ hs))
  intro S hs
  rw [matrix_abs,show modulus ∅ = 1 by simp [modulus]]
  exact h.left _ (Icc_subset_Icc_right (root_le _) (hh.2.2 _ hs))

def roughCell (n z a b : ℕ) :=
  ∑ p ∈ arena n a b, baseValue n (standard n) p * duplex n p (survival z)

lemma span_lower (n p z : ℕ) : 1 ≤ duplex n p (spanCost z) :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))

theorem finite_error (ha : FitsAt n i C A) (hu : arena n a b ⊆ Ioo 0 n) :
    |approximationAt n a b (standard n) A - roughCell n (cut n i) a b| ≤
      C * capacityAt n / (2:ℝ)^i := by
  rw [approximationAt,roughCell,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (ha.loss _ hu))
  refine sum_le_sum fun p _ => ?_
  rw [← mul_sub,abs_mul,lossAt]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (abs_nonneg _) (span_lower ..)) (abs_nonneg _)

lemma contained_all (hw : Piece n a b) : arena n a b ⊆ Ioo 0 n := by
  intro p hp
  have hl := hw.left
  have hr := hw.right
  have hh := mem_Ioc.mp (mem_filter.mp hp).1
  unfold Coupled.start at hl
  unfold Coupled.stop at hr
  exact mem_Ioo.mpr ⟨by omega,by omega⟩

#print axioms relative
#print axioms finite_error
#print axioms contained_all

end ZwsAudit.Twins
end
