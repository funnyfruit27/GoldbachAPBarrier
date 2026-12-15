import ZwsCheckCenterBudget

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

variable {S : ℕ → Finset ℕ} {wt : ℕ → ℕ → ℝ}

lemma wide (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p ≤ 5*n/8 →
      1-ε < coordinate n (n-p) ∧ coordinate n (n-p) ≤ 1 ∧ 1 < n-p := by
  filter_upwards [Cap.powers_enough he 4, logNatTop.eventually (eventually_gt_atTop 0),
      eventually_ge_atTop 8] with n ht hl hn p hu
  have hm : 1 ≤ n-p := by omega
  have hn0 : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have h1 := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (n:ℝ)^(1-ε))
  rw [← Real.rpow_add hn0,show ε+(1-ε) = 1 by ring,Real.rpow_one] at h1
  have h2 : (n:ℝ) < 4*((n-p:ℕ):ℝ) := by exact_mod_cast (show n < 4*(n-p) by omega)
  refine ⟨lt_of_not_ge fun h => ?_,(Screened.coordinate_le hl hm).mpr ?_,by omega⟩
  · linarith only [h1,h2,(Screened.coordinate_le hl hm).mp h]
  rw [Real.rpow_one]
  exact_mod_cast Nat.sub_le n p

theorem move (h : Budget S wt C) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ z : ℝ, 1/2-δ ≤ z → z ≤ 1/2 →
      |bill S wt n pulse - bill S wt n (static z)| ≤ ε * bench n := by
  obtain ⟨hc,h⟩ := h
  obtain ⟨δ,hd,h1⟩ := continuity (div_pos he hc)
  refine ⟨δ,hd,?_⟩
  filter_upwards [h,h1,wide hd] with n hu hv hw ev z hz hz'
  obtain ⟨hs,hc'⟩ := hu ev
  rw [bill,bill,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ε/C * ∑ p ∈ S n, wt n p * Cube.allowance n (n-p) 1 := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨_,h2,h3⟩ := hs p hp
      obtain ⟨h4,h5,hm⟩ := hw p h2
      have hy : |midway n (n-p) - z| ≤ δ := by
        rw [midway,abs_le]
        constructor <;> linarith only [h4,h5,hz,hz',hd]
      have h6 := hv _ hm (midway n (n-p)) z (by rw [midway];linarith only [h5]) (by linarith) hy
      rw [← mul_sub,abs_mul,abs_of_nonneg h3,mul_left_comm (ε/C)]
      exact mul_le_mul_of_nonneg_left h6 h3
    _ ≤ _ := (mul_le_mul_of_nonneg_left hc' (div_pos he hc).le).trans_eq (by field_simp)

#print axioms wide
#print axioms move

end ZwsAudit.Center
end
