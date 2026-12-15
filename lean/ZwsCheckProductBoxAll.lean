import ZwsCheckProductBoxRows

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

def costAt (y h : ℕ) := (picked y (2*h)).card * log (2*h:ℕ)^2

def rich (y : ℕ) :=
  (centres y).filter fun h => capacityAt (2*h) / 1000000000 ≤ costAt y h

theorem all_pairs :
    ∀ᶠ y : ℕ in atTop, ((sizeAt y:ℝ)/480)^2 ≤ ∑ h ∈ centres y, costAt y h := by
  filter_upwards [eventually_ge_atTop 10,many_products] with y hy hh
  have ht : ((pool y).card:ℝ)^2 ≤ ∑ h ∈ centres y, ((picked y (2*h)).card:ℝ) := by
    exact_mod_cast sum_count hy
  refine (pow_le_pow_left₀ (by positivity) hh 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun h hc => ?_
  obtain ⟨h1,h2,_⟩ := room_logs hy (corridor_at hc)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1.le h2 2) (Nat.cast_nonneg _)

lemma size_large (hy : 10 ≤ y) : 10 ≤ sizeAt y :=
  hy.trans (Nat.le_self_pow (by decide : (64:ℕ) ≠ 0) y)

lemma even_room (hy : 10 ≤ y) (hh : h ∈ centres y) :
    2 ≤ 2*h ∧ 0 ≤ sigma (2*h) ∧ 0 < log (2*h:ℕ) := by
  have hh1 := (corridor_at hh).1
  have hs := size_large hy
  have hl : 2 ≤ 2*h := by omega
  exact ⟨hl,zero_le_one.trans (sigma_ge hl (even_two_mul _)),
    log_pos (by exact_mod_cast (by omega : 1 < 2*h))⟩

#print axioms all_pairs
#print axioms even_room

end ZwsAudit.ProductBox
end
