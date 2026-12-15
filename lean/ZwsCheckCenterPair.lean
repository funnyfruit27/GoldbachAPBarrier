import ZwsCheckCenterNormalize

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Center
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def number (n : ℕ) := (pairs n).card * log n^2

lemma prime_weight_eq (n : ℕ) :
    primeWeight Cube.field weights n = ∑ p ∈ pairs n, weights n p := by
  rw [primeWeight,bill,pairs,Sieve.genuine,sum_filter]
  exact sum_congr rfl fun p _ => by unfold raw;split <;> simp

lemma log_lower (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ pairs n,
      (1-ε)*log n ≤ log p ∧ log p ≤ log n := by
  filter_upwards [wide he,eventually_ge_atTop 8,
    logNatTop.eventually (eventually_gt_atTop 0)] with n h hn hl p hp
  have h0 := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have h1 := h p h0.2
  constructor
  · have h2 := h1.1
    rw [coordinate,lt_div_iff₀ hl] at h2
    exact h2.le.trans (Real.log_le_log (by exact_mod_cast (by have := h1.2.2;omega : 0<n-p))
      (Nat.cast_le.mpr (by omega : n-p≤p)))
  exact Real.log_le_log (by exact_mod_cast (by omega : 0<p)) (Nat.cast_le.mpr (by omega : p≤n))

lemma compare (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1-ε) * number n ≤ primeWeight Cube.field weights n ∧
      primeWeight Cube.field weights n ≤ number n := by
  filter_upwards [log_lower he] with n h
  rw [prime_weight_eq,number,← nsmul_eq_mul,← sum_const,mul_sum]
  have hl := Real.log_natCast_nonneg n
  constructor
  · refine sum_le_sum fun p hp => ?_
    rw [weights,logWeight,sq,← mul_assoc,mul_comm _ (Real.log p)]
    exact mul_le_mul_of_nonneg_right (h p hp).1 hl
  refine sum_le_sum fun p hp => ?_
  rw [weights,logWeight,sq]
  exact mul_le_mul_of_nonneg_left (h p hp).2 hl

lemma counting (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → |number n - 8 * mainTerm n| ≤ ε * bench n := by
  obtain ⟨C,hC⟩ := prime_budget
  have hc := hC.1
  have he1 : 0 < ε/2 := by positivity
  filter_upwards [weight_bound hC,compare (by norm_num : (0:ℝ)<1/2),
    compare (by positivity : 0 < ε/(4*C)),normalize hC he1] with n h0 h1 h2 h3 ev
  have h4 : number n ≤ 2*C*bench n := by linarith only [h0 ev,h1.1]
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ε/(4*C))
  rw [show ε/(4*C)*(2*C*bench n)=ε/2*bench n by field_simp;ring] at h5
  change |number n - 8 * bill Cube.field weights n primary| ≤ _
  obtain ⟨hh,hu⟩ := abs_le.mp (h3 ev)
  rw [abs_le]
  constructor <;> linarith only [h2.1,h2.2,hh,hu,h5]

#print axioms prime_weight_eq
#print axioms compare
#print axioms counting

end ZwsAudit.Center
end
