import ZwsCheckSieveLevel
import ZwsCheckSieveData

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {P F : Finset ℕ} {b : ℕ → Fin h} {W : Finset (Finset ℕ)} {w : ℕ → ℝ}

theorem data_sandwich (m n : ℕ) (hh : 0 < h) (hx : 0 ≤ x)
    (hP : ∀ p ∈ P, Nat.Prime p) (hb : partitionOK P x b)
    (hw : ∀ p ∈ F, 0 ≤ w p) :
    approx n F (bot P b m) w ≤ sift n F P w ∧
    sift n F P w ≤ approx n F (top P b m) w := by
  have hs (p : ℕ) := brackets (P:=P) (b:=b) (a:=flag (n-p)) (t':=ltSum) m hh hx
    (fun q hq => ⟨(flag_bounds _ _).1, (flag_bounds _ _).2, prime_log (hP q hq), (hb q hq).1⟩)
  have hD (D) (hd : D ∈ bot P b m) := (level_spec hh hx hP hb hd).1
  rw [sift_expand, approx_expand _ _ _ hD,
    approx_expand (W := top P b m) _ _ _ (fun D hd => hD D (top_sub _ _ _ hd))]
  exact ⟨sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hs p).2.1 (hw p hp)),
    sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hs p).2.2.1 (hw p hp))⟩

theorem discrepancy (hh : 0 < h) (hx : 0 ≤ x) (hP : ∀ p ∈ P, Nat.Prime p)
    (hb : partitionOK P x b) (hW : W ⊆ bot P b m)
    (he : 0 ≤ ε) (hu : ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ level x m →
      |AP n F w q - y * localMass n q| ≤ ε) :
    |approx n F W w - y * alt W (localMass n)| ≤ level x m * ε := by
  unfold approx alt
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ ε ?_).trans ?_
  · intro D hD
    obtain ⟨hp,hq,hq'⟩ := level_spec hh hx hP hb (hW hD)
    rw [mass_product n hp, mul_left_comm y, ← mul_sub, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul]
    exact hu _ hq hq'
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (level_card hh hx hP hb hW) he

theorem sieve_fundamental (m : ℕ) (hm : budget m ≤ 1/2)
    (hx : 0 < x) (hP : ∀ p ∈ P, Nat.Prime p ∧ ltSum p ≤ x)
    (hn : Even n) (hw : ∀ p ∈ F, 0 ≤ w p)
    (hy : 0 ≤ y) (he : 0 ≤ ε) (hu : ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ level x m →
      |AP n F w q - y * localMass n q| ≤ ε) :
    |sift n F P w - y * density (localMass n) P| ≤
      2 * budget m * (y * density (localMass n) P) + level x m * ε := by
  obtain ⟨h,hh,b,hb⟩ := partition_exists x hP
  have hp (p) (hp : p ∈ P) := (hP p hp).1
  have ha (i) (hi : i ∈ P) := mass_bounds hn (hp i hi)
  have hs := partition_weight (a := localMass n) hx hb hp (fun i hi => (ha i hi).2.2)
  obtain ⟨hl,hr⟩ := bracket_error (t':=ltSum) m hh hx.le
    (fun i hi => ⟨(ha i hi).1,(ha i hi).2.1⟩)
    (fun i hi => ⟨prime_log (hp i hi),(hb i hi).1⟩) hs hm
  obtain ⟨h1,h2⟩ := data_sandwich m n hh hx.le hp hb hw
  have h3 := (abs_le.mp
    (discrepancy hh hx.le hp hb (Subset.refl (bot P b m)) he hu)).1
  have h4 := (abs_le.mp (discrepancy hh hx.le hp hb (top_sub P b m) he hu)).2
  rw [abs_le]
  exact ⟨by linarith only [h1, h3, mul_le_mul_of_nonneg_left hl hy],
    by linarith only [h2, h4, mul_le_mul_of_nonneg_left hr hy]⟩

#print axioms data_sandwich
#print axioms discrepancy
#print axioms sieve_fundamental

end ZwsAudit.Sieve
end
