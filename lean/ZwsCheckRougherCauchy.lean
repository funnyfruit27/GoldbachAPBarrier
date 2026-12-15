import ZwsCheckRougherPoint

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum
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

def gateGap (M Q m : ℕ) : ℝ := |gate M m - stencil Q (inclusion M) m|

lemma reverse_price (hn : 1 ≤ n) (hs : U ⊆ Ioo 0 n) (M Q : ℕ) :
    ∑ p ∈ U, gateGap M Q (n-p)^2 ≤ n * (price n (dropped M Q) * envelope n ^ 2) := by
  have hi : Set.InjOn (fun p => n-p) U := by
    intro p hp q hq hh
    have := mem_Ioo.mp (hs hp)
    have := mem_Ioo.mp (hs hq)
    dsimp at hh
    omega
  have hsub : U.image (fun p => n-p) ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have := mem_Ioo.mp (hs hp)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ m ∈ U.image (fun p => n-p), gateGap M Q m^2 := (sum_image hi).symm
    _ ≤ ∑ m ∈ Icc 1 n, gateGap M Q m^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by
      refine le_trans (sum_le_sum fun m hm => ?_) (weighted_tau hn _ (dropped_nn M Q))
      rw [gateGap,sq_abs]
      exact gap_sq (mem_Icc.mp hm).1 M Q

theorem correlated (hn : 1 ≤ n) (hs : U ⊆ Ioo 0 n) (M Q : ℕ) :
    (∑ p ∈ U, tau p * gateGap M Q (n-p)) ^ 2 ≤
      (n:ℝ)^2 * envelope n ^ 6 * price n (dropped M Q) := by
  have hx : U ⊆ Icc 1 n := by
    intro p hp
    exact mem_Icc.mpr ⟨(mem_Ioo.mp (hs hp)).1,(mem_Ioo.mp (hs hp)).2.le⟩
  have hu : ∑ p ∈ U, tau p ^ 2 ≤ n * envelope n ^ 4 :=
    (sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => sq_nonneg _)).trans (square_tau hn)
  refine (sum_mul_sq_le_sq_mul_sq U tau (fun p => gateGap M Q (n-p))).trans ?_
  exact (mul_le_mul hu (reverse_price hn hs M Q) (by positivity)
    (by positivity)).trans_eq (by ring)

#print axioms reverse_price
#print axioms correlated

end ZwsAudit.Rougher
end
