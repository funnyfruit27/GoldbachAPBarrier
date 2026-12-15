import ZwsCheckWindowsTotient

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Windows
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def slot (k d : ℕ) : ℝ := if k ∣ d then (d:ℝ)⁻¹ else 0

lemma slot_nn (k d : ℕ) : 0 ≤ slot k d := by unfold slot; split <;> positivity

lemma slot_total (n : ℕ) (ht : 0 ≤ T) (hk : 1 ≤ k) :
    ∑ d ∈ late n T, slot k d ≤ (1+T)/k := by
  rw [show (∑ d ∈ late n T, slot k d) = ∑ d ∈ divisorsAt n k T, (d:ℝ)⁻¹ by
    simp only [slot,divisorsAt,sum_filter]]
  exact inverse_portion n ht hk

lemma lcm_one (he : e ∈ band n) (hd : d ∈ band n) :
    ((e.lcm d):ℝ)⁻¹ ≤ ∑ k ∈ band n, (k:ℝ) * (slot k e * slot k d) := by
  have h1 := (in_band he).1
  have h2 := (in_band hd).1
  have hg : e.gcd d ∈ band n := mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left d h1,
    (Nat.le_of_dvd h1 (Nat.gcd_dvd_left e d)).trans (mem_Icc.mp he).2⟩
  refine le_trans (le_of_eq ?_) (single_le_sum (f:=fun k : ℕ => (k:ℝ) * (slot k e * slot k d))
    (fun k _ => mul_nonneg (by positivity) (mul_nonneg (slot_nn _ _) (slot_nn _ _))) hg)
  rw [slot,slot,ite_eq_left (Nat.gcd_dvd_left _ _),ite_eq_left (Nat.gcd_dvd_right _ _)]
  have hp : (0:ℝ) < e.lcm d := by exact_mod_cast Nat.lcm_pos h1 h2
  have h : (e.gcd d:ℝ) * (e.lcm d:ℝ) = (e:ℝ) * d := by exact_mod_cast Nat.gcd_mul_lcm e d
  field_simp
  nlinarith only [h]

lemma harm_band (hn : 1 ≤ n) :
    ∑ k ∈ band n, (k:ℝ)⁻¹ ≤ 1 + Real.log n := by
  refine Balance.inverse_sum hn ?_
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : √(n:ℝ) ≤ (n:ℝ) := (sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  exact_mod_cast ((Nat.floor_le (sqrt_nonneg _)).trans he)

theorem lcm_total (hn : 1 ≤ n) (ht : 0 ≤ T) :
    ∑ e ∈ late n T, ∑ d ∈ late n T, ((e.lcm d):ℝ)⁻¹ ≤
      (1+Real.log n) * (1+T)^2 := by
  calc
    _ ≤ ∑ k ∈ band n, (k:ℝ) * (∑ d ∈ late n T, slot k d)^2 := by
      simp only [pow_two,Finset.sum_mul_sum]
      simp only [mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_le_sum fun e he => ?_
      conv_rhs => rw [sum_comm]
      exact sum_le_sum fun d hd => lcm_one (late_sub n T he) (late_sub n T hd)
    _ ≤ ∑ k ∈ band n, (k:ℝ)⁻¹ * (1+T)^2 := by
      refine sum_le_sum fun k hk => ?_
      have hp := (in_band hk).1
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => slot_nn _ _)
        (slot_total n ht hp) 2) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
      field_simp
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (harm_band hn) (by positivity)

#print axioms lcm_one
#print axioms harm_band
#print axioms lcm_total

end ZwsAudit.Windows
end
