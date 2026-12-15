import ZwsCheckCrownQuadratic

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Crown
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

theorem moment :
    ∃ C : ℝ, 0 < C ∧ ∀ {z n Q : ℕ}, 2 ≤ n → Even n → 4 ≤ z → z^12 ≤ n →
      Q^4 ≤ n → ∀ U : Finset ℕ, (∀ p ∈ U, Twins.both n z p) →
      (∀ p ∈ U, Squarefree p) →
      ∑ p ∈ U, plain Q p ^ 2 ≤ C * capacityAt n * (log n / log z) ^ 5 := by
  obtain ⟨K,hK,he⟩ := prime_cube
  refine ⟨26*K,by positivity,?_⟩
  intro z n Q hn ev hz hy hq U hg hs
  have hu := (Nat.le_self_pow (by decide : (12:ℕ) ≠ 0) z).trans hy
  have hb := quantity_price hn ev hz hy hg hq
  have ht := hb.trans (mul_le_mul_of_nonneg_left (he hz hu) (scale_nonneg hn ev z))
  have hd (p : ℕ) (hp : p ∈ U) :
      plain Q p ^ 2 ≤ quantity (later z n) Q p ^ 2 * log n ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (local_cap (hg p hp) (hs p hp) Q) 2
    rwa [sq_abs,mul_pow] at hh
  refine (sum_le_sum hd).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans_eq ?_
  rw [show (5:ℕ) = 3+2 by decide,pow_add,div_pow (log n) (log z) 2]
  unfold Twins.scale capacityAt
  ring

def stretch (i : ℕ) := 2 * (degree i:ℝ)

lemma stretch_pos (i : ℕ) : 0 < stretch i := by
  have hx : 0 < degree i := lt_of_lt_of_le (by decide : 0 < 12) (degree_pos i)
  unfold stretch
  positivity

theorem common_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ,
      ∑ p ∈ common n i j, plain (standard n) p ^ 2 ≤ C * capacityAt n * stretch i ^ 5 := by
  obtain ⟨C,hC,h⟩ := moment
  refine ⟨C,hC,?_⟩
  intro i
  filter_upwards [eventually_ge_atTop 2,border_eventually i 4] with n hn hy ev j
  have hq : standard n ^ 4 ≤ n := by rw [std_cut];exact (brackets n 2).1
  have hs (p : ℕ) (hp : p ∈ common n i j) : Squarefree p :=
    (show node n i p from node_at (full n) (member hp) false).2.2.2.1
  refine (h hn ev hy (border_mature hy) hq _ (fun _ h1 => avoids h1) hs).trans ?_
  have hc := capacity_nonneg hn ev
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (log_nn _) (log_nn _))
    (border_ratio (by omega) hy) 5) (by positivity)

#print axioms moment
#print axioms common_moment

end ZwsAudit.Crown
end
