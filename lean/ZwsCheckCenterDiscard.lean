import ZwsCheckCenterParts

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

def omitted (T : ℝ) (n : ℕ) (U : Finset ℕ) :=
  U.filter fun p => clean n T (n-p) ∧ ¬Squarefree (n-p)

lemma charge (hn : 2 ≤ n) (hm : 1 < n-p) (h1 : coordinate n (n-p) ≤ 1) (T : ℝ) :
    |pulse n (n-p) - reduced T n (n-p)| ≤
      price * sqrt T * Cube.allowance n (n-p) 1 +
      if clean n T (n-p) ∧ ¬Squarefree (n-p) then |pulse n (n-p)| else 0 := by
  have hc := price_pos
  have hh := Cube.allowance_nn n (n-p) 1
  by_cases h : clean n T (n-p)
  · by_cases hs : Squarefree (n-p)
    · rw [exact_point hm h hs,sub_self,abs_zero,ite_eq_right (fun h => h.2 hs)]
      positivity
    rw [ite_eq_left (And.intro h hs)]
    exact (point T n _).trans (le_add_of_nonneg_left (by positivity))
  rw [ite_eq_right (fun hh => h hh.1),add_zero]
  exact (point T n _).trans (master_small hn hm
    ((Screened.coordinate_le (Real.log_pos (by exact_mod_cast hn))
      (Nat.minFac_pos (n-p))).mpr (le_of_not_gt h)) (by rw [midway];linarith only [h1]))

theorem clean_bill (h : Budget S wt C) (hw : Light S wt)
    (ht : 0 < T) (hu : T ≤ 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
    |bill S wt n pulse - bill S wt n (reduced T)| ≤
      (price * sqrt T * C + ε) * bench n := by
  filter_upwards [h.2,repeat_est h hw ht hu he,wide (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop 2] with n hb hl hd hn ev
  have hc := price_pos
  obtain ⟨h0,hc'⟩ := hb ev
  have h1 := hl ev (omitted T n (S n)) (filter_subset _ _) fun p hp => (mem_filter.mp hp).2
  rw [bill,bill,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [add_mul,mul_assoc _ C]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hc' (by positivity :
    0 ≤ price * sqrt T)) h1)
  rw [omitted,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,hx,hw'⟩ := h0 p hp
  obtain ⟨_,hu',hm⟩ := hd _ hx
  rw [← mul_sub,abs_mul,abs_of_nonneg hw']
  refine (mul_le_mul_of_nonneg_left (charge hn hm hu' T) hw').trans_eq ?_
  rw [mul_add,mul_left_comm _ (price * sqrt T),mul_ite,mul_zero]

#print axioms charge
#print axioms clean_bill

end ZwsAudit.Center
end
