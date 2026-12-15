import ZwsCheckCenterPrime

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

def raw (_n m : ℕ) := if m.Prime then (1:ℝ) else 0
def primeWeight (S : ℕ → Finset ℕ) (wt : ℕ → ℕ → ℝ) (n : ℕ) := bill S wt n raw

lemma pay_prime (hp : m.Prime) (hx : 1/2 ≤ coordinate n m) :
    1 ≤ Cube.allowance n m 1 := by
  have h1 : 0 ∈ range (n+2) := by simp
  refine le_trans ?_ (single_le_sum (f:=fun i => Cube.item n m i 1)
    (fun i _ => Cube.item_nn n m i 1) h1)
  have h2 : 1/2 ≤ sqrt (coordinate n m) :=
    (Real.le_sqrt (by norm_num) ((by norm_num : (0:ℝ)≤1/2).trans hx)).mpr (by linarith)
  simp only [Cube.item,Cube.period,Cube.ampl,pow_zero,inv_one,one_pow,one_mul,
    sqrt_one,radProd,hp.primeFactors,prod_singleton,Cube.envelope]
  exact le_min (by norm_num) (by linarith only [h2])

theorem weight_bound (h : Budget S wt C) :
    ∀ᶠ n : ℕ in atTop, Even n → primeWeight S wt n ≤ C * bench n := by
  filter_upwards [h.2,wide (by norm_num : (0:ℝ)<1/2)] with n hb hu ev
  obtain ⟨h1,h2⟩ := hb ev
  refine le_trans ?_ h2
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (h1 p hp).2.2
  rw [raw]
  split
  · rename_i hm
    exact pay_prime hm (by linarith only [(hu _ (h1 p hp).2.1).1])
  exact Cube.allowance_nn _ _ _

theorem normalize (h : Budget S wt C) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      |primeWeight S wt n - 8 * bill S wt n primary| ≤ ε * bench n := by
  have hc := h.1
  let t := ε / (3*C)
  have ht : 0 < t := by unfold t;positivity
  filter_upwards [h.2,wide ht,weight_bound h] with n h0 hw h1 ev
  rw [primeWeight,bill,bill,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ 3*t * primeWeight S wt n := by
      rw [primeWeight,bill,mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨_,hu,hp'⟩ := (h0 ev).1 p hp
      obtain ⟨hl,hx,_⟩ := hw p hu
      have h2 := Cube.x_nn n (n-p)
      rw [raw,primary]
      split
      · have h3 : |1 - coordinate n (n-p)^3| ≤ 3*t := by
          rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ h2 hx))]
          nlinarith only [hl,mul_nonneg (show 0 ≤ 2+coordinate n (n-p) by linarith) (sq_nonneg (1-coordinate n (n-p)))]
        rw [mul_one,show 8*(wt n p*(coordinate n (n-p)^3/8)) =
            wt n p * coordinate n (n-p)^3 by ring,← mul_one_sub,abs_mul,abs_of_nonneg hp']
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right h3 hp'
      simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left (h1 ev) (by positivity :
      0 ≤ 3*t)).trans_eq (by unfold t;field_simp)

#print axioms pay_prime
#print axioms weight_bound
#print axioms normalize

end ZwsAudit.Center
end
