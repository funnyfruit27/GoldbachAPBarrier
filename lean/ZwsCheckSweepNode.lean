import ZwsCheckSweepCross

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

def node (n i x : ℕ) := 0 < x ∧ x ≤ n ∧ n ≤ 4*x ∧
  Squarefree x ∧ num x ≤ depthAt i

def atSide (c : Bool) (n p : ℕ) := if c then n-p else p

lemma node_at (hw : Piece n a b) (hp : p ∈ kept n i j a b) (c : Bool) :
    node n i (atSide c n p) := by
  obtain ⟨hm,hs,ht⟩ := mem_filter.mp (mem_filter.mp hp).1
  obtain ⟨h1,h2⟩ := mem_filter.mp hm
  obtain ⟨h3,h4⟩ := mem_filter.mp h1
  obtain ⟨h5,h6⟩ := mem_Ioc.mp (mem_filter.mp h3).1
  have h7 := hw.left
  have h8 := hw.right
  have h9 := h4.2.1
  unfold Coupled.start at h7
  unfold Coupled.stop at h8
  cases c
  · exact ⟨h4.1,h9.le,by simp [atSide];omega,hs,(le_max_left _ _).trans h2⟩
  exact ⟨Nat.sub_pos_of_lt h9,Nat.sub_le _ _,by simp [atSide];omega,ht,(le_max_right _ _).trans h2⟩

lemma node.gap (h : node n i x) : |log n - log x| ≤ log 4 := by
  obtain ⟨hp,hx,ht,_⟩ := h
  rw [abs_of_nonneg (sub_nonneg.mpr (log_order hx))]
  have hn : 0 < n := hp.trans_le hx
  have hh := Real.log_le_log (by positivity : 0 < (n:ℝ)) (show (n:ℝ) ≤ 4*x by exact_mod_cast ht)
  rw [Real.log_mul (by positivity) (by positivity)] at hh
  linarith

lemma plain_cap (hx : node n i x) (D : ℕ) :
    |plain D x| ≤ factorCost i * log n := by
  have ht := tau_small hx.1 hx.2.2.2.1 hx.2.2.2.2
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right ht (log_nn _)))
  rw [tau,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun d hd => ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le _)).trans ?_
  split
  · have hu := log_order (Nat.le_of_dvd hx.1 (Nat.dvd_of_mem_divisors hd))
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    exact (sub_le_self _ (log_nn d)).trans (log_order hx.2.1)
  rw [abs_zero]
  exact log_nn _

#print axioms node_at
#print axioms plain_cap

end ZwsAudit.Sweep
end
