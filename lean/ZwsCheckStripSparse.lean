import ZwsCheckStripRate

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem fringe_small (hi : 4 ≤ i) (he : 0 < ε) :
    ∃ t : ℕ, 2 ≤ t ∧ ∀ j : ℕ, t ≤ j → ∀ᶠ n : ℕ in atTop, Even n →
    ∀ U : Finset ℕ, (∀ p ∈ U, Twins.both n (cut n i) p) → (∀ p ∈ U, Squarefree p) →
      ((fringe (standard n) (cut n j) U).card:ℝ) * log n ^ 2 ≤ ε * capacityAt n := by
  obtain ⟨C,hC,hc⟩ := slice_price
  obtain ⟨K,hK,hk⟩ := cost_power 1
  have hr := room_pos i
  let B := K * (2:ℝ)^(i+1)
  have hB : 0 < B := by unfold B;positivity
  obtain ⟨t,ht,hu⟩ := unit_small i C (show 0 < ε / (room i * B) by positivity)
  refine ⟨t,ht,?_⟩
  intro j hj
  filter_upwards [hu j hj,eventually_ge_atTop 2,cut_large i 0 4,cut_large j 0 1]
    with n h hn hx hy ev U hg hs
  rw [pow_zero,mul_one] at hx hy
  have hz : 4 ≤ cut n i := by exact_mod_cast hx
  have hR : 1 ≤ cut n j := by exact_mod_cast hy
  have hj1 : 2 ≤ j := ht.trans hj
  have hw : cut n j ≤ standard n := by rw [std_cut];exact cut_dec n hj1
  have h1 := fringe_cost hR hw (standard_square hj1 _) hn ev hz (mature hi hz) hg hs (C:=C) hc
  have h2 := hk hz (cut_below n i)
  rw [one_pow,pow_one,Nat.cast_one] at h2
  have h3 : eulerCost (later (cut n i) n) 1 ≤ B :=
    h2.trans (mul_le_mul_of_nonneg_left (log_ratio (by omega) hz) hK.le)
  have h4 := scaled hn ev hz
  have hp := scale_nonneg hn ev (cut n i)
  have hp1 := unitRate_nn hC.le (cut n i) (cut n j)
  have hp2 : 0 ≤ eulerCost (later (cut n i) n) 1 := by
    unfold eulerCost; exact prod_nonneg fun _ _ => by positivity
  refine (mul_le_mul_of_nonneg_right h1 (sq_nonneg (log n))).trans ?_
  rw [show Twins.scale n (cut n i) * unitRate C (cut n i) (cut n j) *
      eulerCost (later (cut n i) n) 1 * log n ^ 2 =
      Twins.scale n (cut n i) * log n ^ 2 *
      (unitRate C (cut n i) (cut n j) * eulerCost (later (cut n i) n) 1) by ring]
  have hv := capacity_nonneg hn ev
  refine (mul_le_mul h4 (mul_le_mul h h3 hp2 (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  field_simp

#print axioms fringe_small

end ZwsAudit.Strip
end
