import ZwsCheckHingeNormalization
import ZwsCheckCapEuler

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Screened
set_option exponentiation.threshold 12000
set_option maxHeartbeats 385000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
open ZwsAudit.Hinge
open AquilaHinge
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

/- Local extension of ZwsCheckHingeAquila (Apache-2.0). The finite Euler
   comparison here keeps the dependence on the singular series.
   Upstream material: AlpogeAquilaHingeMobiusTotientPowerSaving,
   goldbach-proofs commit 49ca6da4d784375fd8d1b5425b01e4de4047b2f2. -/
private theorem summableOfPrimeProduct (w : ℕ → ℝ) (B : ℝ)
    (h0 : w 0 = 0) (hnonneg : ∀ n, 0 ≤ w n) (h1 : w 1 = 1)
    (hmul : ∀ {m n}, m.Coprime n → w (m*n) = w m*w n)
    (hlocal : ∀ {p}, p.Prime → Summable (fun k : ℕ => w (p^k)))
    (hprod : ∀ s : Finset ℕ, (∏ p ∈ s.filter Nat.Prime, ∑' k : ℕ, w (p^k)) ≤ B) :
    Summable w ∧ (∑' n : ℕ, w n) ≤ B := by
  have hs (t : Finset ℕ) : ∑ n ∈ t, w n ≤ B := by
    classical
    let t₀ := t.erase 0
    let s := t₀.biUnion Nat.primeFactors
    have hfac (n : t₀) : (n:ℕ) ∈ Nat.factoredNumbers s := by
      have hmem := Finset.mem_erase.mp n.property
      refine Nat.mem_factoredNumbers.mpr ⟨hmem.1, ?_⟩
      intro p hp
      apply Finset.mem_biUnion.mpr
      exact ⟨n, n.property, by simpa using hp⟩
    let e : t₀ ↪ Nat.factoredNumbers s :=
      ⟨fun n => ⟨n, hfac n⟩, fun _ _ h => Subtype.ext (congrArg (fun n : Nat.factoredNumbers s => (n:ℕ)) h)⟩
    have hh := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      h1 hmul (fun hp => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)] using hlocal hp)
      s
    have he : (∑ n ∈ t, w n) = (∑ n ∈ t₀, w n) := by
      apply (Finset.sum_subset (Finset.erase_subset 0 t) _).symm
      intro n hn ht
      have h : n = 0 := by
        by_contra hn0
        exact ht (Finset.mem_erase.mpr ⟨hn0, hn⟩)
      simpa only [h] using h0
    calc
      _ = ∑ n ∈ t₀.attach.map e, w (n:ℕ) := by
        rw [he, Finset.sum_map]
        exact (Finset.sum_attach t₀ w).symm
      _ ≤ ∑' n : Nat.factoredNumbers s, w n :=
        Summable.sum_le_tsum (t₀.attach.map e) (fun n _ => hnonneg n) hh.2.summable
      _ ≤ _ := hh.2.tsum_eq.trans_le (hprod s)
  exact ⟨summable_of_sum_le hnonneg hs, (summable_of_sum_le hnonneg hs).tsum_le_of_sum_le hs⟩

private theorem weightedPrimeHasSum (N p : ℕ) (hp : p.Prime) (β : ℝ) (hβ : β < 1) :
    HasSum (fun k : ℕ => weightedCorrection N β (p^k))
      (if p ∣ N then excludedWeight (1-β) p else 1 + ordinaryExtra β p) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := zero_lt_one.trans hp'
  have hp1 : 0 < (p:ℝ)-1 := sub_pos.mpr hp'
  have hq : 0 < 1-(p:ℝ)^(β-1) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg hp' (sub_neg.mpr hβ))
  simp only [weightedCorrection, correctionSequence_apply_prime_pow N p _ hp, Nat.cast_pow]
  have ht : HasSum (fun k : ℕ => |correction (decide (p ∣ N)) p k| * ((p:ℝ)^k)^β)
      (1 + |if p ∣ N then (p:ℝ)⁻¹ else (p:ℝ)⁻¹ - ((p:ℝ)-1)⁻¹| * (p:ℝ)^β /
      (1-(p:ℝ)^(β-1))) := by
    by_cases hd : p ∣ N
    · rw [ite_eq_left hd,decide_eq_true hd]
      exact correctionAbsHasSum true hp.one_lt β hβ
    rw [ite_eq_right hd,decide_eq_false hd]
    exact correctionAbsHasSum false hp.one_lt β hβ
  convert ht using 1
  by_cases hd : p ∣ N
  · rw [ite_eq_left hd, excludedWeight, show -(1-β) = β-1 by ring]
    simp only [hd, ite_true,
      abs_of_nonneg (inv_nonneg.mpr hp0.le)]
    have he : (p:ℝ)⁻¹ * (p:ℝ)^β = (p:ℝ)^(β-1) := by
      rw [← Real.rpow_neg_one (p:ℝ), ← Real.rpow_add hp0, show (-1:ℝ)+β=β-1 by ring]
    rw [he]
    field_simp
    ring
  · rw [ite_eq_right hd, ordinaryExtra]
    simp only [hd, ite_false]
    have he : (p:ℝ)⁻¹ - ((p:ℝ)-1)⁻¹ = -(1/((p:ℝ)*((p:ℝ)-1))) := by
      field_simp
      ring
    rw [he, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/((p:ℝ)*((p:ℝ)-1)))]
    field_simp

lemma scale_cap (hn : 2 ≤ n) (ev : Even n) :
    (∏ p ∈ n.primeFactors, excludedWeight 1 p) ≤ 2*sigma n := by
  have he : (∏ p ∈ n.primeFactors, excludedWeight 1 p) = Cap.scale n := by
    apply prod_congr rfl
    intro p hp
    have hpr := (Nat.prime_of_mem_primeFactors hp).one_lt
    have hp' : 1 < (p:ℝ) := by exact_mod_cast hpr
    have h1 : (p:ℝ) ≠ 0 := by linarith
    have h2 : (p:ℝ)-1 ≠ 0 := by linarith
    rw [excludedWeight,Real.rpow_neg_one]
    field_simp
    ring
  rw [he,Cap.scale_even (by omega) ev]
  have ht : 1 ≤ 2*∏' p : ℕ, twin p := by
    have h := sigma_ge (n:=2) (by decide) (by decide)
    have hf : ({2} : Finset ℕ).filter (fun p : ℕ => 2 < p) = ∅ := by decide
    rw [sigma,Nat.prime_two.primeFactors,hf,prod_empty,mul_one] at h
    exact h
  have hv : (∏ p ∈ n.primeFactors, twin p) ≤ 1 :=
    prod_le_one₀ (fun p _ => (twin_bounds p).1) (fun p _ => (twin_bounds p).2)
  have hl : 0 ≤ Hinge.localFactor n := by
    unfold Hinge.localFactor
    refine prod_nonneg fun p h => ?_
    have h0 : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp h).2
    exact div_nonneg (by linarith) (by linarith)
  have hs := mul_le_mul_of_nonneg_left (hv.trans ht) (show 0 ≤ 2*Hinge.localFactor n by positivity)
  unfold Hinge.localFactor at hs
  unfold Hinge.localFactor sigma
  linarith only [hs]

theorem mass_abs :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → Even N →
      Summable (weightedCorrection N 0) ∧ (∑' n : ℕ, weightedCorrection N 0 n) ≤ C*sigma N := by
  obtain ⟨K,hK,hp⟩ := ordinaryWeight 0 (by norm_num)
  refine ⟨2*K,by positivity,fun N h2 ev => ?_⟩
  have hN : 1 ≤ N := by omega
  have hl := zero_le_one.trans (sigma_ge h2 ev)
  have hδ : 0 < (1:ℝ) := by norm_num
  have hβ : (0:ℝ)<1 := by norm_num
  have hw0 : weightedCorrection N (0:ℝ) 0 = 0 := by simp [weightedCorrection]
  have hw : ∀ n, 0 ≤ weightedCorrection N (0:ℝ) n := fun n =>
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hw1 : weightedCorrection N (0:ℝ) 1 = 1 := by
    simp [weightedCorrection, (correctionSequence_mult N).map_one]
  apply summableOfPrimeProduct _ _ hw0 hw hw1
  · intro m n h
    simp only [weightedCorrection, (correctionSequence_mult N).map_mul_of_coprime h, abs_mul,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  · exact fun hp => (weightedPrimeHasSum N _ hp (0:ℝ) hβ).summable
  · intro S
    let T := S.filter Nat.Prime
    let E := T.filter (fun p => p ∣ N)
    let O := T.filter (fun p => ¬p ∣ N)
    let v (p : ℕ) := ∑' k : ℕ, weightedCorrection N (0:ℝ) (p^k)
    have he : E ⊆ N.primeFactors := by
      intro p h
      obtain ⟨hp, hd⟩ := Finset.mem_filter.mp h
      exact Nat.mem_primeFactors.mpr
        ⟨(Finset.mem_filter.mp hp).2, hd, Nat.ne_zero_of_lt hN⟩
    have hE : ∏ p ∈ E, v p ≤ (2*sigma N) := by
      have hE' : (∏ p ∈ E, v p) = ∏ p ∈ E, excludedWeight (1-(0:ℝ)) p := by
        apply Finset.prod_congr rfl
        intro p hp
        dsimp only [v]
        rw [(weightedPrimeHasSum N p (Nat.prime_of_mem_primeFactors (he hp)) (0:ℝ) hβ).tsum_eq,
          ite_eq_left (Finset.mem_filter.mp hp).2]
      rw [hE', sub_zero]
      refine (Finset.prod_le_prod_of_subset_of_one_le₀ he ?_ ?_).trans (scale_cap h2 ev)
      · exact fun p hp => zero_le_one.trans
          (excludedWeight_ge_one hδ (Nat.prime_of_mem_primeFactors (he hp)).one_lt)
      · exact fun p hp _ => excludedWeight_ge_one hδ (Nat.prime_of_mem_primeFactors hp).one_lt
    have hO : ∏ p ∈ O, v p ≤ K := by
      have ho (p : ℕ) (h : p ∈ O) : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      have hO' : (∏ p ∈ O, v p) = ∏ p ∈ O, (1 + ordinaryExtra (0:ℝ) p) := by
        apply Finset.prod_congr rfl
        intro p h
        dsimp only [v]
        rw [(weightedPrimeHasSum N p (ho p h) (0:ℝ) hβ).tsum_eq,
          ite_eq_right (Finset.mem_filter.mp h).2]
      rw [hO']
      exact hp _ (fun p h => (ho p h).two_le)
    change ∏ p ∈ T, v p ≤ _
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun p => p ∣ N) v]
    change (∏ p ∈ E, v p) * (∏ p ∈ O, v p) ≤ _
    have hnon : 0 ≤ ∏ p ∈ O, v p := Finset.prod_nonneg (fun _ _ => tsum_nonneg fun _ => hw _)
    calc
      _ ≤ ((2*sigma N))*K := mul_le_mul hE hO hnon (by positivity)
      _ = _ := by ring

#print axioms scale_cap
#print axioms mass_abs

end ZwsAudit.Screened
end
