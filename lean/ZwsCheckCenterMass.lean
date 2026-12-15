import ZwsCheckCenterCorrection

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
/- Adapted from the corresponding arithmetic estimates in ZwsCheckHingeAquila.
   Based on AlpogeAquilaHingeMobiusTotientPowerSaving, Apache-2.0.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/49ca6da4d784375fd8d1b5425b01e4de4047b2f2/lean/Conjectures/Goldbach/AlpogeAquilaHingeMobiusTotientPowerSaving.lean
   The new bound at exponent zero keeps the full singular series. -/
open AquilaHinge
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma excluded_le (p : ℕ) (hp : 2 < p) :
    excludedWeight (1-0) p ≤ ((p:ℝ)-1)/((p:ℝ)-2) := by
  have hp' : (2:ℝ) < p := by exact_mod_cast hp
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  have h3 : 0 < (p:ℝ) := by linarith
  rw [excludedWeight,sub_zero,Real.rpow_neg_one,show 1-(p:ℝ)⁻¹ = ((p:ℝ)-1)/p by field_simp,
    inv_div,div_le_div_iff₀ h1 h2]
  nlinarith

theorem excluded (N : ℕ) (hN : 2 ≤ N) (ev : Even N) :
    ∏ p ∈ N.primeFactors, excludedWeight (1-0) p ≤ 2 * sigma N := by
  have h2 : 2 ∈ N.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,even_iff_two_dvd.mp ev,by omega⟩
  have he : N.primeFactors.erase 2 = N.primeFactors.filter (fun p => 2 < p) := by
    ext p
    rw [mem_erase,mem_filter]
    exact ⟨fun h => ⟨h.2,lt_of_le_of_ne (Nat.prime_of_mem_primeFactors h.2).two_le h.1.symm⟩,
      fun h => ⟨h.2.ne',h.1⟩⟩
  rw [← mul_prod_erase _ _ h2,he,show excludedWeight (1-0) 2 = 2 by
    norm_num [excludedWeight,Real.rpow_neg_one]]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (Hinge.factor_le N)) (by norm_num)
  unfold localFactor
  exact Finset.prod_le_prod₀ (fun _ hp => zero_le_one.trans
    (excludedWeight_ge_one (by norm_num) (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt))
    (fun p hp => excluded_le p (mem_filter.mp hp).2)

theorem correction_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → Even N →
      Summable (weightedCorrection N 0) ∧ (∑' n : ℕ, weightedCorrection N 0 n) ≤ C*sigma N := by
  let β : ℝ := 0
  have hβ : β < 1 := by norm_num [β]
  have hδ : 0 < 1-β := sub_pos.mpr hβ
  obtain ⟨C₂, hC₂, hp⟩ := ordinaryWeight β hβ
  refine ⟨2*C₂,by positivity,fun N hN2 ev => ?_⟩
  have hN : 1 ≤ N := by omega
  have hn := excluded N hN2 ev
  have hσ := zero_le_one.trans (sigma_ge hN2 ev)
  have hw0 : weightedCorrection N β 0 = 0 := by simp [weightedCorrection]
  have hw : ∀ n, 0 ≤ weightedCorrection N β n := fun n =>
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hw1 : weightedCorrection N β 1 = 1 := by
    simp [weightedCorrection, (correctionSequence_mult N).map_one]
  apply summableOfPrimeProduct _ _ hw0 hw hw1
  · intro m n h
    simp only [weightedCorrection, (correctionSequence_mult N).map_mul_of_coprime h, abs_mul,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  · exact fun hp => (weightedPrimeHasSum N _ hp β hβ).summable
  · intro S
    let T := S.filter Nat.Prime
    let E := T.filter (fun p => p ∣ N)
    let O := T.filter (fun p => ¬p ∣ N)
    let v (p : ℕ) := ∑' k : ℕ, weightedCorrection N β (p^k)
    have he : E ⊆ N.primeFactors := by
      intro p h
      obtain ⟨hp, hd⟩ := Finset.mem_filter.mp h
      exact Nat.mem_primeFactors.mpr
        ⟨(Finset.mem_filter.mp hp).2, hd, Nat.ne_zero_of_lt hN⟩
    have hE : ∏ p ∈ E, v p ≤ 2*sigma N := by
      have hE' : (∏ p ∈ E, v p) = ∏ p ∈ E, excludedWeight (1-β) p := by
        apply Finset.prod_congr rfl
        intro p hp
        dsimp only [v]
        rw [(weightedPrimeHasSum N p (Nat.prime_of_mem_primeFactors (he hp)) β hβ).tsum_eq,
          ite_eq_left (Finset.mem_filter.mp hp).2]
      rw [hE']
      refine (Finset.prod_le_prod_of_subset_of_one_le₀ he ?_ ?_).trans hn
      · exact fun p hp => zero_le_one.trans
          (excludedWeight_ge_one hδ (Nat.prime_of_mem_primeFactors (he hp)).one_lt)
      · exact fun p hp _ => excludedWeight_ge_one hδ (Nat.prime_of_mem_primeFactors hp).one_lt
    have hO : ∏ p ∈ O, v p ≤ C₂ := by
      have ho (p : ℕ) (h : p ∈ O) : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      have hO' : (∏ p ∈ O, v p) = ∏ p ∈ O, (1 + ordinaryExtra β p) := by
        apply Finset.prod_congr rfl
        intro p h
        dsimp only [v]
        rw [(weightedPrimeHasSum N p (ho p h) β hβ).tsum_eq,
          ite_eq_right (Finset.mem_filter.mp h).2]
      rw [hO']
      exact hp _ (fun p h => (ho p h).two_le)
    change ∏ p ∈ T, v p ≤ _
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun p => p ∣ N) v]
    change (∏ p ∈ E, v p) * (∏ p ∈ O, v p) ≤ _
    have hnon : 0 ≤ ∏ p ∈ O, v p := Finset.prod_nonneg (fun _ _ => tsum_nonneg fun _ => hw _)
    calc
      _ ≤ (2*sigma N)*C₂ := mul_le_mul hE hO hnon (by positivity)
      _ = _ := by ring

#print axioms excluded
#print axioms correction_bound

end ZwsAudit.Center
end
