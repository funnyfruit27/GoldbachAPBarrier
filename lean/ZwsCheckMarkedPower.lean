import ZwsCheckMarkedPrice

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma tax_bound (h : DivBound C δ) (hn : 1 ≤ n) (hu : X ≤ n) :
    tax n X ≤ C * Tune.ceiling C δ * (n:ℝ)^(4*δ:ℝ) := by
  have hs : Icc 1 X ⊆ range (X+1) := fun q hq =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hq).2)
  have h1 := shell_moment h hn (X+1)
  have h2 := h1.trans (mul_le_mul_of_nonneg_right (h.count n hn) (ceiling_nn C δ))
  have h3 := (sum_le_sum_of_subset_of_nonneg hs
    (f:=fun q : ℕ => (q:ℝ)^(1-3*δ:ℝ) * |singularTermBinary q n|) (by intros;positivity)).trans h2
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h3
    (by positivity : 0 ≤ (n:ℝ)^(3*δ:ℝ))).trans_eq ?_)
  · rw [sum_mul]
    refine sum_le_sum fun q hq => ?_
    have hq1 := (mem_Icc.mp hq).1
    have hδ := h.pos
    have ht := Real.rpow_le_rpow (Nat.cast_nonneg q) (Nat.cast_le.mpr ((mem_Icc.mp hq).2.trans hu))
      (by positivity : 0 ≤ 3*δ)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
    rw [mul_right_comm,← Real.rpow_add (by positivity),sub_add_cancel,Real.rpow_one]
  rw [show 4*δ = δ+3*δ by ring,Real.rpow_add (by positivity)]
  ring

theorem attached_bound (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n e X : ℕ}, 1 < e → e ≤ n → X ≤ n →
    X * |attached n e X| ≤ K * (n:ℝ)^ε := by
  let δ := min (ε/6) (1/4)
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : 3*δ ≤ 1 := by linarith only [show δ ≤ 1/4 from min_le_right _ _]
  have hd2 : 6*δ ≤ ε := by linarith only [show δ ≤ ε/6 from min_le_left _ _]
  obtain ⟨C,hC⟩ := div_exists hd hd1
  have := hC.cpos
  have := ceiling_nn C δ
  refine ⟨C^3 * Tune.ceiling C δ + 1,by positivity,?_⟩
  intro n e X h1 h2 h3
  have hn : 1 ≤ n := by omega
  have ht : tau e ≤ C * (n:ℝ)^δ :=
    (hC.count e (by omega)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h2) hd.le) hC.cpos.le)
  refine (attached_cost h1 n X).trans ?_
  refine (mul_le_mul (pow_le_pow_left₀ (tau_nn _) ht 2) (tax_bound hC hn h3)
    (tax_nn _ _) (by positivity)).trans ?_
  calc
    _ = C^3 * Tune.ceiling C δ * (n:ℝ)^(6*δ:ℝ) := by
      rw [show (6*δ:ℝ) = (δ+δ) + 4*δ by ring, Real.rpow_add (by positivity),
        Real.rpow_add (by positivity)]
      ring
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hd2) (by positivity) (by positivity)

#print axioms tax_bound
#print axioms attached_bound

end ZwsAudit.Marked
end
