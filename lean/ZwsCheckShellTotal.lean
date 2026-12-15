import ZwsCheckShellBottom

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Shell
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open ZwsAudit.Cap
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem aggregate (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n →
      fullCost n ≤ 50000 * bench n * Anchor.harmonic (strip n) *
        Anchor.harmonic (medium n) * feeSum n := by
  filter_upwards [two_prime hg] with n h ev
  rw [full_eq,Anchor.harmonic,mul_sum,sum_mul,sum_mul]
  refine sum_le_sum fun u hu => ?_
  rw [Anchor.harmonic,mul_sum,sum_mul]
  refine sum_le_sum fun t ht => ?_
  rw [feeSum,mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hu,_,_,hu'⟩ := in_factors.mp hu
  obtain ⟨ht,_,_,ht'⟩ := in_factors.mp ht
  obtain ⟨hq,_,_,hq'⟩ := in_factors.mp hq
  have hc : n.Coprime (u*q*t) := Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_mul_iff_right.mpr ⟨hu',hq'⟩,ht'⟩
  have h1 := h ev _ (Nat.mul_pos (Nat.mul_pos hu.pos hq.pos) ht.pos) hc.symm (few hu hq ht)
  refine (mul_le_mul_of_nonneg_right h1 (penalty_nn n q)).trans_eq ?_
  simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
  ring

lemma harmonic_nn (V : Finset ℕ) : 0 ≤ Anchor.harmonic V :=
  sum_nonneg fun _ _ => by positivity
lemma rate_nn (n : ℕ) : 0 ≤ feeSum n :=
  sum_nonneg fun q _ => mul_nonneg (penalty_nn n q) (by positivity)

theorem shell_cost (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → fullCost n ≤ 1/10000 * bench n := by
  filter_upwards [aggregate hg,strip_sum,mid_sum,fee_sum,eventually_ge_atTop 72]
    with n h hu ht hq hn ev
  have hb := Hinge.bench_pos hn ev
  have h1 := mul_le_mul_of_nonneg_left hu (show 0 ≤ 50000*bench n by positivity)
  have he := gap_pos
  have h2 := mul_le_mul h1 ht (harmonic_nn _) (by positivity)
  have h3 := mul_le_mul h2 hq (rate_nn _) (by positivity)
  refine (h ev).trans (h3.trans ?_)
  unfold gap
  linarith only [hb]

#print axioms aggregate
#print axioms shell_cost

end ZwsAudit.Shell
end
