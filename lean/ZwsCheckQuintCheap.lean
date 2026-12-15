import ZwsCheckQuintSum
import ZwsCheckBalanceMultiples
import ZwsCheckBalanceReciprocal

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quint
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open LixiangAnalyticNumberTheory.PrimeDistribution
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def Cheap (n : ℕ) (C : ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ n → (d.totient:ℝ)⁻¹ ≤ C * log n / d

theorem cheap : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Cheap n C := by
  let z := exp (-eulerMascheroniConstant)
  have hz : 0 < z := exp_pos _
  have hlim := mertens_third_theorem_tendsto.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨1 + 2/z,by linarith [show 0 < 2/z by positivity],?_⟩
  filter_upwards [hlim.eventually (lt_mem_nhds (show z/2 < z by linarith)),
    logNatTop.eventually (eventually_ge_atTop 1)] with n ht hn d hd hu
  have hl : 0 < log n := by linarith
  have he : z/2 ≤ log n * Sieve.base (head n) := le_of_lt ht
  have hv : 1 ≤ (1+2/z)*log n * Sieve.base d.primeFactors := by
    rw [mul_assoc]
    have h := he.trans (mul_le_mul_of_nonneg_left (base_monotone hu) hl.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+2/z))
    field_simp
    linarith
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hq : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  rw [← one_div, div_le_div_iff₀ hq hp,totient_formula d]
  linarith only [mul_le_mul_of_nonneg_right hv hp.le]

theorem mass_bound (hc : Cheap n C) (h1 : 1 ≤ d) (h2 : d ≤ n) :
    0 ≤ localMass n d ∧ localMass n d ≤ C * log n / d := by
  unfold localMass
  have he := hc d h1 h2
  split
  · exact ⟨by positivity,he⟩
  exact ⟨le_rfl,le_trans (by positivity) he⟩

lemma direct (hw : Window n a b) (d : ℕ) :
    |AP n (samples a b) logWeight d| ≤ n / (d:ℝ) * log n := by
  have hl : 0 ≤ log n := by linarith [hw.high]
  rw [AP]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => log n) (fun p hp => ?_)).trans ?_
  · obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1
    have h := hw.endpoint h1.le h2
    rw [logWeight,abs_of_nonneg (log_nonneg (by linarith [h.1] : (1:ℝ) ≤ p))]
    exact h.2.2.2
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (multi_count hw d) hl

#print axioms cheap
#print axioms direct

end ZwsAudit.Quint
end
