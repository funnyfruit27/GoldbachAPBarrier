import ZwsCheckSieveCore

noncomputable section
open MeasureTheory Filter
namespace ZwsAudit.Sieve

def Original : Prop :=
by
  classical
  exact
    let alpha : ℕ → ℝ := fun N => 1 / Real.log N
    let beta : ℝ := 1 / 8
    let strip : ℕ → Set ℂ := fun N => {s | alpha N < s.re ∧ s.re < beta}
    let hardyWeight : ℕ → ℝ → ℝ := fun N τ =>
      Real.exp (2 * alpha N * τ) + Real.exp (2 * beta * τ)
    let measure : ℕ → MeasureTheory.Measure ℝ := fun N =>
      MeasureTheory.Measure.withDensity MeasureTheory.volume
        (fun τ => ENNReal.ofReal (hardyWeight N τ))
    let H : ℕ → Type := fun N => MeasureTheory.Lp ℂ 2 (measure N)
    let evalIntegrand : (N : ℕ) → H N → ℂ → ℝ → ℂ :=
      fun N v s τ => v τ * Complex.exp (s * τ)
    let eval : (N : ℕ) → H N → ℂ → ℂ := fun N v s =>
      (↑(Real.sqrt (2 * Real.pi)) : ℂ)⁻¹ * ∫ τ : ℝ, evalIntegrand N v s τ
    let twin : ℕ → ℝ := fun p =>
      if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let sigma : ℕ → ℝ := fun N => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
    let diagonal : ℕ → ℂ → ℕ → ℂ := fun N w n =>
      if 0 < n ∧ Nat.Coprime n N then
        (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0
    let euler : ℕ → ℂ → ℕ → ℂ := fun N w p =>
      if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1
    let gammaRatio : ℂ → ℂ := fun s =>
      Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)
    let logDeriv : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun _ _ χ s => deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)
    let kernel : (N : ℕ) → [NeZero N] → ℂ → ℂ → ℂ := fun N _ s z =>
      let w := s + star z
      let P := (2 / (N.totient : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
          logDeriv N χ s * star (logDeriv N χ z)
      let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
        (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
      (P - (∑' n : ℕ, diagonal N w n) - M) / ((1 + s) * (1 + star z))
    let realizes : (N : ℕ) → [NeZero N] → (H N →L[ℂ] H N) → Prop :=
      fun N _ T => ∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
        Summable (fun n => ‖diagonal N (s + star z) n‖) ∧
        Multipliable (euler N (s + star z)) ∧
        (∀ χ : DirichletCharacter ℂ N, χ (-1) = -1 →
          χ.LFunction (1 / 2 + s) ≠ 0 ∧ χ.LFunction (1 / 2 + z) ≠ 0) ∧
        (∀ v : H N, MeasureTheory.Integrable (evalIntegrand N v s) ∧
          MeasureTheory.Integrable (evalIntegrand N v z)) ∧
        ∃ k : H N, (∀ v : H N, eval N v z = inner ℂ k v) ∧ eval N (T k) s = kernel N s z
    let spectrum : (N : ℕ) → [NeZero N] → (HilbertBasis ℕ ℂ (H N)) → (ℕ → ℝ) → Prop :=
      fun N _ basis mu => ∃ T : H N →L[ℂ] H N,
        realizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
          Summable (fun j => mu j ^ 2) ∧
          (∀ j, T (basis j) = (↑(mu j) : ℂ) • basis j)
    let rho : ℝ → ℝ := fun u =>
      if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1 - u))) else 0
    let theta : ℕ → ℝ := fun p => if p.Prime then Real.log p else 0
    let k : ℕ → ℕ := fun N => max 1 ⌊(Real.log N) ^ 2⌋₊
    let mass : ℝ := ∫ u : ℝ, rho u ^ 2
    let energy : ℝ := ∫ u : ℝ, deriv rho u ^ 2
    let U : ℕ → ℝ := fun l =>
      Real.exp 2 / (2 * Real.pi) * (1 + 256 * (l : ℝ) ^ 2 * energy / mass)
    let rankAtLeast : (ℕ → ℝ) → ℕ → ℝ → Prop := fun mu l t =>
      ∃ ix : Fin l → ℕ, Function.Injective ix ∧ ∀ i, t < mu (ix i)
    let centralMass : ℕ → ℝ := fun N =>
      (∑ m ∈ (Finset.Ico 1 N).filter (fun m : ℕ =>
        (m : ℝ) / N ∈ Set.Icc (3 / 8 : ℝ) (5 / 8)),
        theta m * theta (N - m)) / N
    Multipliable twin ∧ 0 < mass ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → Real.exp 10 < (N : ℝ) →
        localGRH N → centralMass N ≤ mass * sigma N / (32 * (k N : ℝ)) →
        ∃ (basis : HilbertBasis ℕ ℂ (H N)) (mu : ℕ → ℝ), spectrum N basis mu ∧
          rankAtLeast mu (k N) (sigma N / (4 * Real.sqrt (U (k N))))

theorem positive_mass : 0 < mass := by
  have mf : Measurable (fun t : ℝ => rho t ^ 2) := by
    have eq : rho = (Set.Ioo (0:ℝ) 1).indicator (fun t => Real.exp (-1/(t*(1-t)))) := by
      ext t
      simp only [rho,Set.indicator,Set.mem_Ioo]
    rw [eq]
    exact (Measurable.indicator (by fun_prop) measurableSet_Ioo).pow_const _
  have fint : Integrable (fun t : ℝ => rho t ^ 2) := by
    have h : Integrable ((Set.Ioo (0:ℝ) 1).indicator (fun _ => (1:ℝ))) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp [Real.volume_Ioo]))
    refine h.mono' mf.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simp only [Set.indicator,Set.mem_Ioo,rho]
    split
    · rename_i h
      have le : Real.exp (-1/(t*(1-t))) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg h.1.le (sub_nonneg.mpr h.2.le)))
      exact pow_le_one₀ (Real.exp_pos _).le le
    · norm_num
  apply (integral_pos_iff_support_of_nonneg (fun t => sq_nonneg (rho t)) fint).mpr
  have sub : Set.Ioo (0:ℝ) 1 ⊆ Function.support (fun t => rho t ^ 2) := by
    intro t ht
    rw [Function.mem_support]
    simp only [rho,ite_eq_left (show 0 < t ∧ t < 1 from ht)]
    exact pow_ne_zero _ (Real.exp_pos _).ne'
  exact lt_of_lt_of_le (by simp [Real.volume_Ioo]) (measure_mono sub)

def LocalGRH (N : ℕ) : Prop :=
  ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2


theorem goal_of_escape
    (h : ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n → threshold n < centralMass n) :
    Original := by
  obtain ⟨d,hd⟩ := eventually_atTop.mp h
  refine ⟨twin_converges,positive_mass,d,?_⟩
  intro n _ hn he _ hg hm
  exact False.elim ((hd n hn he hg).not_ge hm)

#print axioms positive_mass
#print axioms goal_of_escape

end ZwsAudit.Sieve
end
