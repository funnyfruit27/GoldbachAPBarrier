import ZwsCheckRougherCompare
import Mathlib.Data.Finset.NatDivisors

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile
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

open scoped Pointwise

def tau (m : ℕ) : ℝ := m.divisors.card

lemma tau_nn (m : ℕ) : 0 ≤ tau m := by unfold tau;positivity

lemma tau_mul (d m : ℕ) : tau (d*m) ≤ tau d * tau m := by
  unfold tau
  rw [Nat.divisors_mul]
  exact_mod_cast (Finset.card_mul_le (s:=d.divisors) (t:=m.divisors))

lemma by_factors (n : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    ∑ m ∈ Icc 1 n, ∑ e ∈ m.divisors, f e (m/e) ≤
    ∑ e ∈ Icc 1 n, ∑ j ∈ Icc 1 n, f e j := by
  let S := (Icc 1 n).sigma (fun m => Nat.divisors m)
  let w : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun z => (z.2,z.1/z.2)
  let v : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun z => ⟨z.1*z.2,z.1⟩
  have he (z) (hz : z ∈ S) : v (w z) = z := by
    obtain ⟨m,e⟩ := z
    have hd := Nat.dvd_of_mem_divisors (mem_sigma.mp hz).2
    change (⟨e*(m/e),e⟩ : Σ _ : ℕ, ℕ) = ⟨m,e⟩
    rw [Nat.mul_div_cancel' hd]
  have hi : Set.InjOn w S := fun x hx y hy h =>
    (he x hx).symm.trans ((congrArg v h).trans (he y hy))
  have hs : S.image w ⊆ (Icc 1 n) ×ˢ Icc 1 n := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨hm,hd⟩ := mem_sigma.mp ht
    have hl := Nat.le_of_dvd (mem_Icc.mp hm).1 (Nat.dvd_of_mem_divisors hd)
    exact mem_product.mpr ⟨Zero.div_range hm hd,mem_Icc.mpr
      ⟨Nat.div_pos hl (Nat.pos_of_mem_divisors hd),(Nat.div_le_self _ _).trans (mem_Icc.mp hm).2⟩⟩
  rw [sum_sigma' (σ:=fun _ => ℕ),← sum_product']
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f:=fun z => f z.1 z.2)
    (fun z _ _ => hf _ _))
  rw [sum_image hi]

lemma div_harmonic (hn : 1 ≤ n) :
    ∑ m ∈ Icc 1 n, tau m / m ≤ envelope n ^ 2 := by
  have hh := (Balance.inverse_sum hn le_rfl).trans (env_big n)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hh 2)
  rw [sq,sum_mul]
  simp only [mul_sum]
  have hx := by_factors n (fun e j => (e:ℝ)⁻¹ * (j:ℝ)⁻¹) (by intros;positivity)
  refine le_trans ?_ hx
  refine sum_le_sum fun m _ => le_of_eq ?_
  rw [tau,div_eq_mul_inv,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun e he => by
    rw [← mul_inv,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)]

#print axioms tau_mul
#print axioms by_factors
#print axioms div_harmonic

end ZwsAudit.Rougher
end
