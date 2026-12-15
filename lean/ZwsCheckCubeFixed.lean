import ZwsCheckCubeRough

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open ZwsAudit.Shell
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def cap (T : ℝ) := 4 * (2:ℝ)^⌊1/T⌋₊
lemma cap_pos (T : ℝ) : 0 < cap T := by unfold cap;positivity

lemma point (hw : Window n (n/2) (5*n/8)) (hm : room n (n-p)) (ht : 0 < T)
    (hp : p ∈ field n) (hc : clean n T (n-p)) :
    |five n p| ≤ cap T * log n^2 := by
  have hn := hw.large
  have hl : 0 < log n := by linarith only [hw.high]
  obtain ⟨h1,h2,h3,h4⟩ := inside hw hp
  have hr := rank_card (by omega : 0 < n-p) h2.le (by omega) ht hc
  have hu := active_bound hl hm (by positivity : (0:ℝ) ≤ 2^⌊1/T⌋₊)
    (fun r => (psi_bound (endA n r) (endB n r) hm.2.2).trans
        (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hr))
  refine (five_le _ _).trans ?_
  rw [value,abs_mul,logWeight,abs_of_nonneg (mul_nonneg hl.le (Real.log_natCast_nonneg p))]
  have hlog := Real.log_le_log (by exact_mod_cast h3 : (0:ℝ)<p) (Nat.cast_le.mpr h4)
  rw [cap,mul_comm _ (log n^2),sq]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hlog hl.le) hu (abs_nonneg _) (by positivity)

theorem drift_card (hw : Window n (n/2) (5*n/8)) (hr : ∀ p ∈ field n, room n (n-p))
    (ht : 0 < T) (hs : U ⊆ field n) (hu : ∀ p ∈ U, clean n T (n-p)) :
    drift n U ≤ U.card * (cap T * log n^2) := by
  have h := sum_le_sum (s:=U) fun p hp => point hw (hr p (hs hp)) ht (hs hp) (hu p hp)
  rwa [sum_const,nsmul_eq_mul] at h

#print axioms cap_pos
#print axioms point
#print axioms drift_card

end ZwsAudit.Cube
end
