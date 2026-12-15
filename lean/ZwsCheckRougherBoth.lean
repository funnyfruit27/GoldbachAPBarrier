import ZwsCheckRougherCauchy

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def arena (n a b : ℕ) : Finset ℕ :=
  (Ioc a b).filter (fun p => ¬Nat.Prime p ∧ ¬Nat.Prime (n-p))

def roughCorrelation (n a b Q M : ℕ) :=
  ∑ p ∈ (arena n a b).filter (fun p => (n-p).Coprime M), profile Q p * log (n-p:ℕ)

def assessment (n a b Q M : ℕ) := opportunity n a b + roughCorrelation n a b Q M

lemma contained (h : Ready n Q C T) (hw : Piece n a b) : arena n a b ⊆ Ioo 0 n := by
  intro p hp
  obtain ⟨h1,h2⟩ := h.both_large hw (mem_filter.mp hp).1
  exact mem_Ioo.mpr ⟨by omega,by omega⟩

lemma correction_eq (n a b Q M : ℕ) :
    assessment n a b Q M - predicted n a b Q (inclusion M) =
    ∑ p ∈ arena n a b, profile Q p * log (n-p:ℕ) *
        (gate M (n-p) - stencil Q (inclusion M) (n-p)) := by
  rw [assessment,predicted,add_sub_add_left_eq_sub,roughCorrelation,sum_filter,restricted,arena,
    ← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by
    unfold gate filtered
    split <;> ring

lemma correction_bound (h : Ready n Q C T) (hw : Piece n a b) (M : ℕ) :
    |assessment n a b Q M - predicted n a b Q (inclusion M)| ≤
    66 * envelope n ^ 4 * (∑ p ∈ arena n a b, tau p * gateGap M Q (n-p)) := by
  rw [correction_eq,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p hp => ?_)
  have hh := mem_Ioo.mp (contained h hw hp)
  have h1 := point_profile h.pos h.startQ h.limit hh.1 hh.2.le
  have h2 : log (n-p:ℕ) ≤ envelope n := (log_order (Nat.sub_le _ _)).trans (log_env _)
  have := env_nn n
  have := tau_nn p
  rw [abs_mul,abs_mul,abs_of_nonneg (log_nn _)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (log_nn _) (by positivity))
    (abs_nonneg _)).trans_eq (by unfold gateGap;ring)

theorem assessment_square (h : Ready n Q C T) (hw : Piece n a b) (M : ℕ) :
    (assessment n a b Q M - predicted n a b Q (inclusion M)) ^ 2 ≤
    4356 * (n:ℝ)^2 * envelope n ^ 14 * price n (dropped M Q) := by
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (correction_bound h hw M) 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (correlated h.pos (contained h hw) M Q)
    (sq_nonneg _)).trans_eq (by ring)

#print axioms correction_eq
#print axioms assessment_square

end ZwsAudit.Rougher
end
