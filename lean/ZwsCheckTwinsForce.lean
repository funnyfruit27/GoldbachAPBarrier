import ZwsCheckTwinsFinal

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

def weak (n i : ℕ) := (refined n i (start n) (stop n)).filter
  (fun p => profile (standard n) p < 0)

lemma weak_dominates (n i : ℕ) :
    -total n (refined n i (start n) (stop n)) ≤ -total n (weak n i) := by
  apply neg_le_neg
  rw [total,total,weak,sum_filter]
  refine sum_le_sum fun p _ => ?_
  unfold baseValue
  split
  · exact le_rfl
  rename_i h
  exact mul_nonneg (le_of_not_gt h) (log_nn _)

theorem shortfall (g : Global) :
    ∃ t : ℕ, 20 ≤ t ∧ ∀ i : ℕ, t ≤ i → ∀ᶠ n : ℕ in atTop,
      Even n → centralMass n ≤ ZwsAudit.threshold n →
      capacityAt n / 8 ≤ -total n (refined n i (start n) (stop n)) := by
  obtain ⟨t,ht,h⟩ := approximate g (by norm_num : (0:ℝ) < 1/32)
  refine ⟨t,ht,?_⟩
  intro i hi
  filter_upwards [h i hi,eventually_ge_atTop 72,logNatTop.eventually (eventually_ge_atTop 64),
    logNatTop.eventually (eventually_ge_atTop mass)] with n hh hn hl hm ev hx
  have hu := (abs_le.mp (hh ev _ _ (full n))).1
  rw [prediction,opportunity,total_pair (by omega : 1 ≤ n)] at hu
  have ht : ZwsAudit.threshold n ≤ sigma n / 32 := by
    have hk : log n ≤ (ZwsAudit.k n:ℝ) := by
      rw [ZwsAudit.k,Nat.cast_max]
      apply le_max_of_le_right
      nlinarith only [Nat.lt_floor_add_one (log n ^ 2),hl]
    have hp : 0 < (ZwsAudit.k n:ℝ) := by linarith
    have hs := zero_le_one.trans (sigma_ge (by omega : 2 ≤ n) ev)
    rw [ZwsAudit.threshold,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right (hm.trans hk) hs]
  have hw : (n:ℝ) ≤ 5 * Tune.length (start n) (stop n) := by
    rw [Tune.length,Nat.card_Ioc]
    exact_mod_cast (show n ≤ 5 * (stop n - start n) by unfold Coupled.stop Coupled.start;omega)
  have hs := zero_le_one.trans (sigma_ge (by omega : 2 ≤ n) ev)
  unfold capacityAt at hu ⊢
  linarith only [hu,mul_le_mul_of_nonneg_right hw hs,
    mul_le_mul_of_nonneg_left (hx.trans ht) (Nat.cast_nonneg n),mul_nonneg (Nat.cast_nonneg n) hs]

#print axioms weak_dominates
#print axioms shortfall

end ZwsAudit.Twins
end
