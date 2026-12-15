import ZwsCheckProductBoxSetup

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.ProductBox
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

lemma weight_window (hy : 1 ≤ y) (k : ℕ) :
    (∑ p ∈ sliceAt y k, Abel.primeWeight p) =
      Abel.weightSum (y^(k+1)) - Abel.weightSum (y^k) := by
  have h1 : (Nat.primesLE (y^(k+1))).filter (fun p => ¬y^k < p) =
      Nat.primesLE (y^k) := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE,not_lt]
    have hx : y^k ≤ y^(k+1) := Nat.pow_le_pow_right hy (by omega)
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hx,h.2⟩,h.1⟩⟩
  have h := sum_filter_add_sum_filter_not (Nat.primesLE (y^(k+1)))
    (fun p => y^k < p) Abel.primeWeight
  rw [h1] at h
  exact eq_sub_of_add_eq h

lemma prime_mass (hy : 10 ≤ y) (ht : 4*Abel.toll ≤ log y) (k : ℕ) :
    (1:ℝ)/(2*((k:ℝ)+1)) ≤ ∑ p ∈ sliceAt y k, (p:ℝ)⁻¹ := by
  have h0 : 1 ≤ y := by omega
  have hl : 0 < log y := log_pos (by exact_mod_cast (by omega : 1 < y))
  have h1 := (abs_le.mp (Abel.first_prime (one_le_pow₀ h0 : 1 ≤ y^(k+1)))).1
  have h2 := (abs_le.mp (Abel.first_prime (one_le_pow₀ h0 : 1 ≤ y^k))).2
  rw [Nat.cast_pow,log_pow,Nat.cast_add,Nat.cast_one] at h1
  rw [Nat.cast_pow,log_pow] at h2
  have h3 : log y / 2 ≤ ∑ p ∈ sliceAt y k, Abel.primeWeight p := by
    rw [weight_window h0]
    linarith only [h1,h2,ht]
  have hp (p : ℕ) (hp : p ∈ sliceAt y k) :
      Abel.primeWeight p ≤ (((k:ℝ)+1)*log y) * (p:ℝ)⁻¹ := by
    have hh : log p ≤ log (y^(k+1):ℕ) := log_order (in_slice.mp hp).2.2
    rw [Nat.cast_pow,log_pow,Nat.cast_add,Nat.cast_one] at hh
    rw [Abel.primeWeight,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have hu := h3.trans (sum_le_sum hp)
  rw [← mul_sum] at hu
  refine le_of_mul_le_mul_left ?_ (show 0 < ((k:ℝ)+1)*log y by positivity)
  exact le_trans (le_of_eq (by field_simp)) hu

#print axioms weight_window
#print axioms prime_mass

end ZwsAudit.ProductBox
end
