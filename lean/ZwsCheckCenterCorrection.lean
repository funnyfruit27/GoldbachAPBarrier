import ZwsCheckCubePurge
import ZwsCheckHingeSmall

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

theorem summableOfPrimeProduct (w : ℕ → ℝ) (B : ℝ)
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

private noncomputable def firstCorrection (b : Bool) (p : ℕ) : ℝ :=
  if b then (p:ℝ)⁻¹ else (p:ℝ)⁻¹ - ((p:ℝ)-1)⁻¹

private theorem correctionAbsHasSum (b : Bool) {p : ℕ} (hp : 1 < p) (β : ℝ) (hβ : β < 1) :
    HasSum (fun k : ℕ => |correction b p k| * ((p:ℝ)^k)^β)
      (1 + |firstCorrection b p| * (p:ℝ)^β / (1-(p:ℝ)^(β-1))) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := zero_lt_one.trans hp'
  have hq : ‖(p:ℝ)^(β-1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp0.le _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp' (sub_neg.mpr hβ)
  let w (k : ℕ) := |correction b p k| * ((p:ℝ)^k)^β
  have heq (k : ℕ) :
      w (k+1) = (|firstCorrection b p| * (p:ℝ)^β)*((p:ℝ)^(β-1))^k := by
    change |firstCorrection b p * ((p:ℝ)⁻¹)^k| * ((p:ℝ)^(k+1))^β = _
    rw [abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hp0.le) _), pow_succ,
      Real.mul_rpow (pow_nonneg hp0.le _) hp0.le, ← Real.rpow_natCast_mul hp0.le,
      ← Real.rpow_natCast ((p:ℝ)⁻¹) k, ← Real.rpow_natCast ((p:ℝ)^(β-1)) k,
      ← Real.rpow_neg_one (p:ℝ), ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp0.le]
    rw [show (β-1)*(k:ℝ) = (k:ℝ)*β+((-1:ℝ)*(k:ℝ)) by ring, Real.rpow_add hp0]
    ring
  have h := (hasSum_geometric_of_norm_lt_one hq).mul_left
    (|firstCorrection b p| * (p:ℝ)^β)
  have h' : HasSum (fun k : ℕ => w (k+1))
      ((|firstCorrection b p| * (p:ℝ)^β) * (1-(p:ℝ)^(β-1))⁻¹) := by
    simpa only [heq] using h
  have hh := (hasSum_nat_add_iff (f := w) 1).1 h'
  simpa [w, Finset.sum_range_one, AquilaHinge.correction, div_eq_mul_inv, add_comm] using hh


theorem weightedPrimeHasSum (N p : ℕ) (hp : p.Prime) (β : ℝ) (hβ : β < 1) :
    HasSum (fun k : ℕ => weightedCorrection N β (p^k))
      (if p ∣ N then excludedWeight (1-β) p else 1 + ordinaryExtra β p) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := zero_lt_one.trans hp'
  have hp1 : 0 < (p:ℝ)-1 := sub_pos.mpr hp'
  have hq : 0 < 1-(p:ℝ)^(β-1) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg hp' (sub_neg.mpr hβ))
  simp only [weightedCorrection, correctionSequence_apply_prime_pow N p _ hp, Nat.cast_pow]
  convert correctionAbsHasSum (decide (p ∣ N)) hp.one_lt β hβ using 1
  by_cases hd : p ∣ N
  · rw [ite_eq_left hd, excludedWeight, show -(1-β) = β-1 by ring]
    simp only [firstCorrection, decide_eq_true_eq, hd, ite_true,
      abs_of_nonneg (inv_nonneg.mpr hp0.le)]
    have he : (p:ℝ)⁻¹ * (p:ℝ)^β = (p:ℝ)^(β-1) := by
      rw [← Real.rpow_neg_one (p:ℝ), ← Real.rpow_add hp0, show (-1:ℝ)+β=β-1 by ring]
    rw [he]
    field_simp
    ring
  · rw [ite_eq_right hd, ordinaryExtra]
    simp only [firstCorrection, decide_eq_true_eq, hd, ite_false]
    have he : (p:ℝ)⁻¹ - ((p:ℝ)-1)⁻¹ = -(1/((p:ℝ)*((p:ℝ)-1))) := by
      field_simp
      ring
    rw [he, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/((p:ℝ)*((p:ℝ)-1)))]
    field_simp

#print axioms weightedPrimeHasSum

end ZwsAudit.Center
end
