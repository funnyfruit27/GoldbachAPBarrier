import ZwsCheckPositiveWitness

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem congruent (he : e.Coprime d) (hr : e.Coprime r) (n : ℕ) :
    ∃ c : ℕ, ∀ s : ℕ, r*s ≤ n →
      (d ∣ s ∧ e ∣ n-r*s ↔ s ≡ c [MOD d*e]) := by
  obtain ⟨j,hj,hz⟩ := Nat.chineseRemainder (Nat.coprime_mul_iff_right.mpr ⟨hr,he⟩) n 0
  obtain ⟨t,ht⟩ := Nat.modEq_zero_iff_dvd.mp hz
  rw [ht,mul_assoc] at hj
  refine ⟨d*t,fun s hs => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul he.symm,← Nat.modEq_zero_iff_dvd,
    ← Nat.modEq_iff_dvd' hs]
  have h0 : d*t ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  refine and_congr ⟨fun h => h.trans h0.symm,fun h => h.trans h0⟩ ?_
  exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime hr (h.trans hj.symm),
    fun h => (h.mul_left r).trans hj⟩

theorem residue_width (d c n a b u r : ℕ) (hd : 1 ≤ d) :
    |((((zone n a b u r).filter fun s => s ≡ c [MOD d]).card:ℝ) -
      width n a b u r / d)| ≤ 2 := by
  unfold width zone
  by_cases h : lower n b u r ≤ upperIndex n a r
  · rw [Nat.card_Ioc,Nat.cast_sub h]
    exact count_interval hd h c
  rw [Ioc_eq_empty_of_le (le_of_not_ge h)]
  norm_num

theorem lattice (hw : Window n a b) (hr : 1 ≤ r) (he : 1 ≤ e) (hd : 1 ≤ d)
    (hc : e.Coprime d) (hp : e.Coprime r) (u : ℕ) :
    |(∑ s ∈ zone n a b u r, flag s d * flag (n-r*s) e) -
      width n a b u r * ((d:ℝ)⁻¹ * (e:ℝ)⁻¹)| ≤ 2 := by
  obtain ⟨c,hc'⟩ := congruent hc hp n
  have h : (∑ s ∈ zone n a b u r, flag s d * flag (n-r*s) e) =
      (((zone n a b u r).filter fun s => s ≡ c [MOD d*e]).card:ℝ) := by
    rw [← sum_boole]
    refine sum_congr rfl fun s hs => ?_
    simp only [← hc' s ((in_zone hw hr).mp hs).2.1,flag,flag]
    by_cases h1 : d ∣ s <;> by_cases h2 : e ∣ n-r*s <;> simp [h1,h2]
  rw [h,← mul_inv,← Nat.cast_mul,← div_eq_mul_inv]
  exact residue_width _ _ _ _ _ _ _ (Nat.mul_pos hd he)

#print axioms congruent
#print axioms residue_width
#print axioms lattice

end ZwsAudit.Positive
end
