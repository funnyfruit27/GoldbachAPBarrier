import ZwsCheckPrimeMarkPeaks

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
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

lemma ridge_nn (Q D E t : ℕ) : 0 ≤ ridge Q D E t := sum_nonneg fun _ _ => by positivity

lemma switch (Q D E X : ℕ) :
    (∑ t ∈ later X Q, (t:ℝ)⁻¹ * ridge Q D E t) =
    ∑ r ∈ later E Q, (r:ℝ)⁻¹ * ridge Q D X r := by
  simp only [ridge,links,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  rw [mul_comm r t]
  split <;> ring

def pairSum (Q D E X : ℕ) :=
  ∑ t ∈ later X Q, (t:ℝ)⁻¹ * ridge Q D E t ^ 2

lemma ridge_corner (hu : ∀ r : ℕ, 0 < r → ridge Q D X r ≤ α)
    (hv : ∀ t : ℕ, 0 < t → ridge Q D E t ≤ β) (hb : 0 ≤ β) :
    pairSum Q D E X ≤ β * (α * price E Q) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show
      ∑ t ∈ later X Q, (t:ℝ)⁻¹ * ridge Q D E t ≤ α * price E Q from ?_) hb)
  · rw [pairSum,mul_sum]
    refine sum_le_sum fun t ht => ?_
    rw [sq,mul_left_comm β]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hv _ (later_prime _ _ _ ht).pos) (ridge_nn ..)) (by positivity)
  rw [switch,price,mul_sum]
  exact sum_le_sum fun r hr => by
    rw [mul_comm α]
    exact mul_le_mul_of_nonneg_left (hu r (later_prime _ _ _ hr).pos) (by positivity)

theorem linked :
    ∃ K : ℝ, 0 < K ∧ ∀ k u : ℕ, 6 ≤ k → ∀ᶠ n : ℕ in atTop,
    pairSum (standard n) (ceilingAt n k) (cut n u) (cut n 6) ≤
      K * (u+1:ℝ) * 2^u / (2^k)^2 := by
  obtain ⟨C,hc,h⟩ := long_price
  refine ⟨6400*C,by positivity,?_⟩
  intro k u hk
  filter_upwards [max_ridge hk 6,max_ridge hk u,cut_ge_nat u 4] with n ha hb hz
  refine (ridge_corner ha hb (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h hz)
    (by positivity : 0 ≤ (2:ℝ)^(6+1)*5/2^k)) (by positivity : 0 ≤ (2:ℝ)^(u+1)*5/2^k)).trans_eq ?_
  rw [pow_succ (2:ℝ) u]
  norm_num
  field_simp
  ring

#print axioms ridge_nn
#print axioms switch
#print axioms ridge_corner
#print axioms linked

end ZwsAudit.PrimeMark
end
