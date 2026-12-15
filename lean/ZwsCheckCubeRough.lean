import ZwsCheckCubeRange
import ZwsCheckCubePay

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

def field (n : ℕ) := samples (n/2) (5*n/8)
def drift (n : ℕ) (U : Finset ℕ) := ∑ p ∈ U, |five n p|

lemma five_le (n p : ℕ) : |five n p| ≤ |value n p| := by
  unfold five
  split
  · exact (abs_neg _).le
  rw [abs_zero]
  exact abs_nonneg _

lemma reflected (hw : Window n (n/2) (5*n/8)) (hs : U ⊆ field n) (T : ℝ) :
    log n * ∑ p ∈ U, logWeight p * allowance n (n-p) T ≤ whole n T := by
  refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hw.high] : 0 ≤ Real.log n)
  let J := U.image (fun p => n-p)
  have hJ : J ⊆ Ico 2 n := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨hl,hu,_⟩ := inside hw (hs hp)
    exact mem_Ico.mpr ⟨hl,hu⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hJ
    (fun m _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (allowance_nn n m T)))
  have hi : Set.InjOn (fun p => n-p) (U : Set ℕ) := by
    intro p hp q hq eq
    have := inside hw (hs hp)
    have := inside hw (hs hq)
    dsimp at eq
    omega
  unfold J
  rw [sum_image hi]
  apply le_of_eq
  refine sum_congr rfl (fun p hp => ?_)
  obtain ⟨_,_,_,hpn⟩ := inside hw (hs hp)
  rw [Nat.sub_sub_self hpn,ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp (hs hp)).2]
  rfl

lemma tiny_drift (hw : Window n (n/2) (5*n/8)) (hr : ∀ p ∈ field n, room n (n-p))
    (hs : U ⊆ field n) (hU : ∀ p ∈ U, ¬clean n T (n-p)) :
    drift n U ≤ 4 * cubic * whole n T := by
  have hn := hw.large
  have hl : 0 < log n := by linarith only [hw.high]
  have hc := cubic_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reflected hw hs T) (by positivity :
    0 ≤ 4*cubic))
  rw [drift,mul_sum,mul_sum]
  refine sum_le_sum fun p hp => (five_le n p).trans ?_
  have hm := (inside hw (hs hp)).1
  have hx := (Screened.coordinate_le hl (Nat.minFac_pos (n-p))).mpr (le_of_not_gt (hU p hp))
  have hb := active_bound hl (hr p (hs hp)) (mul_nonneg hc.le (allowance_nn n (n-p) T))
    (fun r => psi_small (by omega) hm hx (endA n r) (endB n r))
  rw [value,abs_mul,abs_of_nonneg (mul_nonneg hl.le (show 0 ≤ logWeight p from Real.log_natCast_nonneg p))]
  refine (mul_le_mul_of_nonneg_left hb (mul_nonneg hl.le (show 0 ≤ logWeight p from
    Real.log_natCast_nonneg p))).trans_eq ?_
  ring

#print axioms reflected
#print axioms tiny_drift

end ZwsAudit.Cube
end
