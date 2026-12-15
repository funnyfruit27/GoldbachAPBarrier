import ZwsCheckMarkedTable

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

variable {f : ℕ → ℕ → ℝ}

lemma second_step (hf : admissible f) (hp : 1 ≤ p) (hm : 1 ≤ m) (M K Q : ℕ) :
    |stencil Q (mask M Q (fun a => f a (m.gcd K))) p - matrixValue Q M K f p m| ≤
      tau p ^ 2 * debris K Q m := by
  rw [matrixValue,stencil_apply hp,stencil_apply hp,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_dvd_price p) (debris_nn K Q m))
  rw [sum_mul]
  refine sum_le_sum fun e _ => ?_
  split
  · exact stencil_accuracy (hf.row M Q e) hm K Q
  rw [sub_zero,abs_zero]
  exact mul_nonneg (tau_nn _) (debris_nn ..)

theorem admissible.accuracy (hf : admissible f) (hp : 1 ≤ p) (hm : 1 ≤ m) (M K Q : ℕ) :
    |f (p.gcd M) (m.gcd K) - matrixValue Q M K f p m| ≤
      debris M Q p + tau p ^ 2 * debris K Q m := by
  have h1 := stencil_accuracy (f:=fun a => f a (m.gcd K))
    (fun a => hf.2 a (m.gcd K)) hp M Q
  rw [one_mul] at h1
  exact (abs_sub_le _ _ _).trans (add_le_add h1 (second_step hf hp hm M K Q))

def valued (n a b Q M K : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ p ∈ arena n a b, baseValue n Q p * f (p.gcd M) ((n-p).gcd K)

def approximation (n a b Q M K : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ p ∈ arena n a b, baseValue n Q p * matrixValue Q M K f p (n-p)

lemma base_fee (h : Ready n Q C T) (hp : p ∈ Ioo 0 n) :
    |baseValue n Q p| ≤ 66 * envelope n ^ 4 * tau p := by
  have hl := mem_Ioo.mp hp
  have h1 := point_profile h.pos h.startQ h.limit hl.1 hl.2.le
  have h2 : log (n-p:ℕ) ≤ envelope n := (log_order (Nat.sub_le _ _)).trans (log_env _)
  have := env_nn n
  have := tau_nn p
  rw [baseValue,abs_mul,abs_of_nonneg (log_nn _)]
  exact (mul_le_mul h1 h2 (log_nn _) (by positivity)).trans_eq (by ring)

lemma two_errors (hf : admissible f) (h : Ready n Q C T) (hw : Piece n a b) (M K : ℕ) :
    |valued n a b Q M K f - approximation n a b Q M K f| ≤
      66 * envelope n ^ 4 * (∑ p ∈ arena n a b, tau p * debris M Q p) +
      66 * envelope n ^ 4 * ∑ p ∈ arena n a b, tau p ^ 3 * debris K Q (n-p) := by
  rw [valued,approximation,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p hp => ?_)
  have hh := contained h hw hp
  have hn := mem_Ioo.mp hh
  have := tau_nn p
  have := env_nn n
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul (base_fee h hh) (hf.accuracy hn.1 (by omega : 1 ≤ n-p) M K Q)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

#print axioms admissible.accuracy
#print axioms two_errors

end ZwsAudit.Marked
end
