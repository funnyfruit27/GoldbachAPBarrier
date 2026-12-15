import ZwsCheckZeroRowCost

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem profile_range (u : ℕ) (hr : 1 ≤ r) :
    profile u mob r = ∑ d ∈ r.divisors.filter (· ≤ u), mob d := by
  have he : (Icc 1 u).filter (· ∣ r) = r.divisors.filter (· ≤ u) := by
    ext d
    rw [mem_filter,mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2,by omega⟩,h.1.2⟩,fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hr,h.2⟩,h.1.1⟩⟩
  rw [profile,← sum_filter,he]

theorem profile_cap (hz : Restrict n y) (hr : 1 ≤ r) (hh : r ≤ n/u) :
    |profile u mob r| ≤ y := by
  rw [profile_range u hr]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun d _ => mob_le d)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
    (hz.count r hr ((hh.trans (Nat.div_le_self n u)).trans hz.in_range))

theorem scaled_root (hr : 1 ≤ r) (hh : r ≤ n/u) (hu : 1 ≤ u) :
    Real.sqrt (n/r:ℕ) ≤ (n:ℝ)/r / Real.sqrt u := by
  have hm : u ≤ n/r := (Nat.le_div_iff_mul_le hr).mpr (by
    rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hu).mp hh)
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  apply (le_div_iff₀ (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hm))
    (Real.sqrt_nonneg _)).trans ?_
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact (le_div_iff₀ hr').mpr (by exact_mod_cast Nat.div_mul_le_self n r)

def rowRate (n u Q : ℕ) (K y : ℝ) :=
  (Q:ℝ)^3 * (2*K+3) * Real.log n ^ 2 / Real.sqrt u +
    (y*cap) / (Q:ℝ)^(1/8:ℝ)

theorem rate_nn (hK : 0 ≤ K) (hy : 0 ≤ y) (n u Q : ℕ) : 0 ≤ rowRate n u Q K y := by
  unfold rowRate
  have := cap_nn
  positivity

theorem form_rate (hw : Window n a b) (hr : 1 ≤ r) (hh : r ≤ n/u)
    (hz : Restrict n y) (hQ : 1 ≤ Q) (hQu : Q ≤ u) (h : GoodTheta K) (hK : 0 ≤ K)
    (hu : 2 ≤ u) (hl : 1 ≤ Real.log u) :
    |profile u mob r| * |row n a b u r (model n Q) Λ - ideal n a b u r| ≤
      y * (n:ℝ) * rowRate n u Q K y * (r:ℝ)⁻¹ := by
  have hy := zero_le_one.trans hz.large
  have hu' : 1 ≤ u := by omega
  refine (mul_le_mul (profile_cap hz hr hh) (one_form hw hr hh hz hQ hQu h hK hu hl)
    (abs_nonneg _) hy).trans ?_
  unfold lineCost rowRate
  have hm := scaled_root hr hh hu'
  have hb := mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ y * (Q:ℝ)^3 * (2*K+3) * Real.log n ^ 2)
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb]

#print axioms profile_cap
#print axioms scaled_root
#print axioms form_rate

end ZwsAudit.Zero
end
