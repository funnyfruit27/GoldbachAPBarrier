import ZwsCheckMarkedShift

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def shellFee := Zero.cap * (1+log 8)

lemma shell_nn : 0 ≤ shellFee := mul_nonneg Zero.cap_nn
  (add_nonneg zero_le_one (Real.log_nonneg (by norm_num)))

lemma thin_strip (he : 1 ≤ e) (Q : ℕ) :
    ∑ s ∈ Ioc (Q/e) (8*Q/e), Zero.coeff s ≤ shellFee := by
  have hh : Ioc (Q/e) (8*Q/e) ⊆ Windows.late ((8*Q/e)^2) (log 8) := by
    intro s hs
    obtain ⟨hl,hx⟩ := mem_Ioc.mp hs
    rw [Windows.late,Windows.portion_spec (sqrt_nonneg _),Nat.cast_pow,
      Real.sqrt_sq (Nat.cast_nonneg _),exp_log (by norm_num)]
    refine ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hl),by exact_mod_cast hx,(div_lt_iff₀ (by norm_num)).mpr ?_⟩
    have h2 := (Nat.div_lt_iff_lt_mul he).mp hl
    have h3 : 8*Q/e < s*8 := (Nat.div_lt_iff_lt_mul he).mpr (by
      rw [mul_assoc,mul_left_comm s 8]
      exact Nat.mul_lt_mul_of_pos_left h2 (by decide))
    exact_mod_cast h3
  refine (sum_le_sum (fun s _ => coeff_small s)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg hh (by intros;positivity)).trans ?_
  exact Windows.phi_total _ (Real.log_nonneg (by norm_num))

lemma weight_prefix (hn : 1 ≤ n) (he : 1 ≤ e) (hq : Q ≤ n) :
    ∑ q ∈ short e 0 Q, |weight q e| ≤ tau e * envelope n := by
  refine (weight_short he 0 Q).trans (mul_le_mul_of_nonneg_left ?_ (tau_nn _))
  have h1 : Ioc (0/e) (Q/e) = Icc 1 (Q/e) := by
    ext
    rw [Nat.zero_div,mem_Ioc,mem_Icc]
    omega
  rw [h1]
  exact level_upper hn ((Nat.div_le_self Q e).trans hq)

lemma weight_strip (he : 1 ≤ e) (Q : ℕ) :
    ∑ q ∈ short e Q (8*Q), |weight q e| ≤ tau e * shellFee :=
  (weight_short he _ _).trans (mul_le_mul_of_nonneg_left (thin_strip he Q) (tau_nn _))

#print axioms thin_strip
#print axioms weight_prefix
#print axioms weight_strip

end ZwsAudit.Marked
end
