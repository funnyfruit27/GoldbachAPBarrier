import ZwsCheckTuneDensity

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Tune
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def gap (Q : ℕ) := levelSum (8*Q) - levelSum Q

lemma good_coeff (hq : 1 ≤ Q) (h : q ∈ good Q) : (8 * (Q:ℝ))⁻¹ ≤ Zero.coeff q := by
  obtain ⟨hs,hb⟩ := Finset.mem_sdiff.mp h
  have hx := (Finset.mem_sdiff.mp hs).1
  have hf : Squarefree q := by
    by_contra hu
    exact hb (mem_filter.mpr ⟨hx,hu⟩)
  have hq' := (mem_Icc.mp hx).1
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq'
  have hl : (q.totient:ℝ) ≤ 8 * Q := by
    exact_mod_cast (Nat.totient_le q).trans (mem_Icc.mp hx).2
  rw [Zero.coeff,sq_mob hf,one_div]
  exact (inv_le_inv₀ (by positivity) ht).mpr hl

theorem gap_lower (hq : 1 ≤ Q) : 1/8 ≤ gap Q := by
  have he : Icc 1 Q ⊆ Icc 1 (8*Q) := Icc_subset_Icc le_rfl (by omega)
  rw [gap,levelSum,levelSum,← sum_sdiff_eq_sub he]
  have h0 : (0:ℝ) < Q := by positivity
  calc
    _ = (Q:ℝ) * (8*Q:ℝ)⁻¹ := by field_simp
    _ ≤ ((good Q).card:ℝ) * (8*Q:ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right (good_size hq) (by positivity)
    _ = ∑ _ ∈ good Q, (8*Q:ℝ)⁻¹ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ d ∈ good Q, Zero.coeff d := sum_le_sum fun _ h => good_coeff hq h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (show good Q ⊆ shellSet Q from sdiff_subset)
      fun _ _ _ => coeff_nonneg _

lemma level_nn (Q : ℕ) : 0 ≤ levelSum Q := sum_nonneg fun _ _ => coeff_nonneg _

def envelope (n : ℕ) := (1+Zero.cap) * (2+log n)

lemma env_nn (n : ℕ) : 0 ≤ envelope n :=
  mul_nonneg (add_nonneg zero_le_one Zero.cap_nn) (add_nonneg (by norm_num) (log_nn _))

lemma env_big (n : ℕ) : 1 + log n ≤ envelope n := by
  have := (mul_nonneg Zero.cap_nn (log_nn n))
  unfold envelope
  linarith [Zero.cap_nn]

theorem level_upper (hn : 1 ≤ n) (hQ : Q ≤ n) : levelSum Q ≤ envelope n := by
  have hp : 0 < (n:ℝ) := by positivity
  have he : Icc 1 Q ⊆ Windows.late (n^2) (1+log n) := by
    intro d hd
    obtain ⟨ha,hb⟩ := mem_Icc.mp hd
    rw [Windows.late,Windows.portion_spec (sqrt_nonneg _),Nat.cast_pow,Real.sqrt_sq hp.le]
    refine ⟨ha,by exact_mod_cast hb.trans hQ,?_⟩
    have ht : (n:ℝ) < exp (1+log n) := (Real.log_lt_iff_lt_exp hp).mp (by linarith)
    exact ((div_lt_one (exp_pos _)).mpr ht).trans_le (by exact_mod_cast ha)
  have ht : 0 ≤ 1+log n := add_nonneg zero_le_one (log_nn _)
  refine (sum_le_sum (s:=Icc 1 Q) (fun q _ => coeff_small q)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg he (by intros; positivity)).trans ?_
  exact (Windows.phi_total (n^2) ht).trans (by unfold envelope; linarith [log_nn n])

#print axioms gap_lower
#print axioms level_upper

end ZwsAudit.Tune
end
