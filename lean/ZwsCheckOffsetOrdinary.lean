import ZwsCheckSieveLocal

noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace ZwsAudit.Offset
open ZwsAudit.Sieve
variable {n m i j h r p q d X Y M A B C D R a e : ℕ} {x y t H ε δ K : ℝ}
variable {P F : Finset ℕ} {b : ℕ → Fin h} {W : Finset (Finset ℕ)} {w : ℕ → ℝ}

/-- Local probability for an integer without a primality constraint. -/
def ordinary (q : ℕ) := (q:ℝ)⁻¹

theorem model_mul (D : Finset ℕ) :
    ∏ q ∈ D, ordinary q = ordinary (modulus D) := by
  simp [ordinary,modulus,prod_inv_distrib]

theorem ordinary_bounds (hp : p.Prime) :
    0 ≤ ordinary p ∧ ordinary p ≤ 1/2 ∧ ordinary p ≤ 2/(p:ℝ) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : (0:ℝ) < p := by linarith
  rw [ordinary,← one_div]
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) hp',
    div_le_div_of_nonneg_right (by norm_num) hpos.le⟩

theorem ordinary_error (hh : 0 < h) (hx : 0 ≤ x) (hP : ∀ p ∈ P, Nat.Prime p)
    (hb : partitionOK P x b) (hW : W ⊆ bot P b m)
    (he : 0 ≤ ε) (hu : ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ level x m →
      |AP n F w q - y * ordinary q| ≤ ε) :
    |approx n F W w - y * alt W ordinary| ≤ level x m * ε := by
  unfold approx alt
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ ε ?_).trans ?_
  · intro D hD
    obtain ⟨_,hq,hq'⟩ := level_spec hh hx hP hb (hW hD)
    rw [model_mul D, mul_left_comm y, ← mul_sub, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul]
    exact hu _ hq hq'
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (level_card hh hx hP hb hW) he

theorem ordinary_sieve (m : ℕ) (hm : budget m ≤ 1/2)
    (hx : 0 < x) (hP : ∀ p ∈ P, Nat.Prime p ∧ ltSum p ≤ x)
    (hw : ∀ p ∈ F, 0 ≤ w p)
    (hy : 0 ≤ y) (he : 0 ≤ ε) (hu : ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ level x m →
      |AP n F w q - y * ordinary q| ≤ ε) :
    |sift n F P w - y * density ordinary P| ≤
      2 * budget m * (y * density ordinary P) + level x m * ε := by
  obtain ⟨h,hh,b,hb⟩ := partition_exists x hP
  have hp (p) (hp : p ∈ P) := (hP p hp).1
  have ha (i) (hi : i ∈ P) := ordinary_bounds (hp i hi)
  have hs := partition_weight (a := ordinary) hx hb hp (fun i hi => (ha i hi).2.2)
  obtain ⟨hl,hr⟩ := bracket_error (t':=ltSum) m hh hx.le
    (fun i hi => ⟨(ha i hi).1,(ha i hi).2.1⟩)
    (fun i hi => ⟨prime_log (hp i hi),(hb i hi).1⟩) hs hm
  obtain ⟨h1,h2⟩ := data_sandwich m n hh hx.le hp hb hw
  have h3 := (abs_le.mp
    (ordinary_error hh hx.le hp hb (Subset.refl (bot P b m)) he hu)).1
  have h4 := (abs_le.mp (ordinary_error hh hx.le hp hb (top_sub P b m) he hu)).2
  rw [abs_le]
  exact ⟨by linarith only [h1, h3, mul_le_mul_of_nonneg_left hl hy],
    by linarith only [h2, h4, mul_le_mul_of_nonneg_left hr hy]⟩

#print axioms model_mul
#print axioms ordinary_error
#print axioms ordinary_sieve

end ZwsAudit.Offset
end
