import ZwsCheckWindowsCut

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Windows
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

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma hs_eq (n : ℕ) :
    ∑ d ∈ Icc 1 n, (d:ℝ)⁻¹ = (harmonic n:ℝ) := by
  rw [harmonic_eq_sum_Icc,Rat.cast_sum]
  simp only [Rat.cast_inv,Rat.cast_natCast]

lemma harmonic_part {Y : ℝ} (hy : 0 ≤ Y) (ht : 0 ≤ T) :
    ∑ d ∈ portion Y T, (d:ℝ)⁻¹ ≤ 1 + T := by
  rcases le_or_gt 1 Y with h|h
  · have he : Icc 1 ⌊Y / exp T⌋₊ ⊆ Icc 1 ⌊Y⌋₊ :=
      Icc_subset_Icc le_rfl (Nat.floor_mono (div_le_self hy (Real.one_le_exp ht)))
    have h0 := log_le_harmonic_floor (Y/exp T) (by positivity)
    rw [log_div (by positivity) (exp_pos _).ne',log_exp] at h0
    have h1 := harmonic_floor_le_one_add_log Y h
    rw [portion,sum_sdiff_eq_sub he,hs_eq,hs_eq]
    linarith only [h0,h1]
  have he : portion Y T = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun d hd => ?_
    obtain ⟨h1,h2,_⟩ := (portion_spec hy d).mp hd
    exact h.not_ge ((show (1:ℝ) ≤ d by exact_mod_cast h1).trans h2)
  rw [he,sum_empty]
  positivity

def divisorsAt (n k : ℕ) (T : ℝ) := (late n T).filter (fun d => k ∣ d)

lemma dilation (n : ℕ) (T : ℝ) (hk : 1 ≤ k) :
    divisorsAt n k T =
      (portion (√(n:ℝ)/k) T).image (fun i => i*k) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have h (i : ℕ) : i*k ∈ late n T ↔ i ∈ portion (√(n:ℝ)/k) T := by
    rw [late,portion_spec (sqrt_nonneg _),portion_spec (by positivity),Nat.cast_mul,
      le_div_iff₀ hp,div_right_comm,div_lt_iff₀ hp]
    have e : 1 ≤ i*k ↔ 1 ≤ i := by
      exact ⟨fun h => Nat.pos_of_ne_zero (by intro he;rw [he,zero_mul] at h;omega),
        fun h => Nat.mul_pos h hk⟩
    rw [e]
  ext d
  rw [divisorsAt,mem_filter,mem_image]
  constructor
  · rintro ⟨hh,⟨i,hi⟩⟩
    rw [mul_comm] at hi
    exact ⟨i,(h i).mp (hi ▸ hh),hi.symm⟩
  rintro ⟨i,h1,rfl⟩
  exact ⟨(h i).mpr h1,dvd_mul_left _ _⟩

lemma inverse_portion (n : ℕ) (ht : 0 ≤ T) (hk : 1 ≤ k) :
    ∑ d ∈ divisorsAt n k T, (d:ℝ)⁻¹ ≤ (1+T)/k := by
  rw [dilation n T hk,sum_image (by exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hk h)]
  simp only [Nat.cast_mul,mul_inv_rev,← mul_sum]
  rw [div_eq_inv_mul (1+T)]
  exact mul_le_mul_of_nonneg_left (harmonic_part (by positivity) ht) (by positivity)

#print axioms harmonic_part
#print axioms dilation
#print axioms inverse_portion

end ZwsAudit.Windows
end
