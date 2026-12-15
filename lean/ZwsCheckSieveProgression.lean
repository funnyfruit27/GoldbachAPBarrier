import ZwsCheckSieveSW

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {a b : ℕ}

theorem interval_ap (hw : Window n a b) (q : ℕ) :
    AP n (samples a b) logWeight q = thetaAP b q n - thetaAP a q n := by
  let T (j : ℕ) := (Ioc 0 j).filter fun p => p.Prime ∧ p ≡ n [MOD q]
  have h : T a ⊆ T b := by
    intro p hp
    obtain ⟨hu,hv⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hu).1,(mem_Ioc.mp hu).2.trans hw.sorted⟩, hv⟩
  have hs : (samples a b).filter (fun p => q ∣ n - p) = T b \ T a := by
    ext p
    rw [Finset.mem_sdiff]
    simp only [samples, T, mem_filter, mem_Ioc]
    have hh : b ≤ n := hw.ab.2.2
    by_cases hp : p ≤ b
    · rw [← Nat.modEq_iff_dvd' (hp.trans hh)]
      constructor
      · rintro ⟨⟨⟨hp1,hp2⟩,hpr⟩,hc⟩
        exact ⟨⟨⟨by omega,hp2⟩,hpr,hc⟩,fun h => hp1.not_ge h.1.2⟩
      · rintro ⟨⟨⟨h0,h1⟩,h2,h3⟩,hn⟩
        exact ⟨⟨⟨lt_of_not_ge fun ht => hn ⟨⟨h0,ht⟩,h2,h3⟩, h1⟩,h2⟩,h3⟩
    · simp [hp]
  rw [AP,hs, sum_sdiff_eq_sub h, thetaAP_eq_sum_Ioc,thetaAP_eq_sum_Ioc,
    Nat.floor_natCast,Nat.floor_natCast]
  rfl

theorem nonreduced (hw : Window n a b) (hx : (q:ℝ) ≤ Real.log n)
    (hc : ¬ n.Coprime q) (w : ℕ → ℝ) (hq : 1 ≤ q) : AP n (samples a b) w q = 0 := by
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨hu,hv⟩ := mem_filter.mp hp
  obtain ⟨ht,hpr⟩ := mem_filter.mp hu
  have had := mem_Ioc.mp ht
  have he := (Nat.modEq_iff_dvd' (had.2.trans hw.ab.2.2)).mpr hv
  have hqp : q < p := (hw.above hx).trans had.1
  have he' := hpr.coprime_iff_not_dvd.mpr (fun hd => hqp.not_ge (Nat.le_of_dvd hq hd))
  exact (hc (show n.gcd q = 1 by rw [← he.gcd_eq]; exact he')).elim

theorem sw_ap : ∃ K : ℝ, 0 < K ∧ ∀ {n a b : ℕ}, Window n a b →
    ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ Real.log n →
    |AP n (samples a b) logWeight q - expected a b * localMass n q| ≤ K*n/Real.log n := by
  obtain ⟨K, hK, h⟩ := sw_endpoints
  refine ⟨2*K, by positivity, ?_⟩
  intro n a b hw q hq hx
  by_cases hc : n.Coprime q
  · have ha := h hw a le_rfl hw.sorted q hq hx hc
    have hb := h hw b hw.sorted le_rfl q hq hx hc
    rw [interval_ap hw, localMass,ite_eq_left hc, expected, ← div_eq_mul_inv, sub_div]
    simp only [abs_le, div_eq_mul_inv] at ha hb ⊢
    constructor <;> linarith
  rw [nonreduced hw hx hc _ hq,localMass,ite_eq_right hc,mul_zero,sub_zero,abs_zero]
  exact div_nonneg (by positivity) (Real.log_natCast_nonneg _)

theorem log_comparison (hw : Window n a b) (q : ℕ) :
    (Real.log n - 1) * AP n (samples a b) (fun _ => 1) q ≤ AP n (samples a b) logWeight q ∧
    AP n (samples a b) logWeight q ≤ Real.log n * AP n (samples a b) (fun _ => 1) q := by
  unfold AP
  rw [mul_sum,mul_sum]
  constructor <;> refine sum_le_sum fun p hp => ?_
  all_goals
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1
    obtain ⟨_,_,hl,hu⟩ := hw.endpoint h1.le h2
    rw [mul_one, logWeight]
    linarith

#print axioms interval_ap
#print axioms nonreduced
#print axioms sw_ap
#print axioms log_comparison

end ZwsAudit.Sieve
end
