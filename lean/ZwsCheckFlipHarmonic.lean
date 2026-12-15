import ZwsCheckCapMertens

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

theorem log_floor_gap (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.log t + Real.log (Real.log n) ≤ Real.log (Real.log (Cap.level n t)) + ε := by
  filter_upwards [(large_level ht).eventually (eventually_ge_atTop 2),
    (logNatTop.comp (large_level ht)).eventually (eventually_ge_atTop (Real.log 2 / ε)),
    eventually_ge_atTop 2] with n hn hx hn'
  have ha := (log_cap hn' (by omega : 1 ≤ Cap.level n t)).2
  have h0 : 0 < Real.log (Cap.level n t) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Cap.level n t))
  have h1 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn')
  have hh : Real.log 2 / ε ≤ Real.log (Cap.level n t) := hx
  rw [div_le_iff₀ he] at hh
  have h2 : t*Real.log n / Real.log (Cap.level n t) - 1 ≤ ε := by
    rw [sub_le_iff_le_add,div_le_iff₀ h0]
    linarith only [ha,hh]
  have h3 := (Real.log_le_sub_one_of_pos (div_pos (mul_pos ht h1) h0)).trans h2
  rw [Real.log_div (by positivity) h0.ne',Real.log_mul ht.ne' h1.ne'] at h3
  linarith

theorem upper_recip (ht : 0 < t) (hx : t ≤ x) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∑ r ∈ factorsAt n t x, (r:ℝ)⁻¹ ≤ Real.log (x/t) + ε := by
  obtain ⟨M,_,C,hC,_,h⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  have hu : 0 < ε/3 := by positivity
  have h0 (d : ℕ) (hd : 3 ≤ d) :
      |(∑ p ∈ primesTo d, (p:ℝ)⁻¹) - (Real.log (Real.log d)+M)| ≤ C/Real.log d := by
    refine le_trans (le_of_eq ?_) (h d hd).2.1
    simp only [one_div,primesTo,Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.filter_eq]
  have h1 (z : ℝ) (hz : 0 < z) :
      ∀ᶠ n : ℕ in atTop, 3 ≤ Cap.level n z ∧
        |(∑ p ∈ primesTo (Cap.level n z), (p:ℝ)⁻¹) -
          (Real.log (Real.log (Cap.level n z))+M)| ≤ ε/3 := by
    filter_upwards [(large_level hz).eventually (eventually_ge_atTop 3),
      (logNatTop.comp (large_level hz)).eventually (eventually_ge_atTop (C/(ε/3)))] with n hn hx'
    have hl : 0 < Real.log (Cap.level n z) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < Cap.level n z))
    refine ⟨hn,(h0 _ hn).trans ?_⟩
    rw [div_le_iff₀ hl,mul_comm]
    exact (div_le_iff₀ hu).mp hx'
  have hx' := ht.trans_le hx
  filter_upwards [h1 x hx',h1 t ht,log_floor_gap ht hu,eventually_ge_atTop 2] with n hp hq hr hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hs : primesTo (Cap.level n t) ⊆ primesTo (Cap.level n x) := filter_subset_filter _
    (Icc_subset_Icc le_rfl (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 hx)))
  have hp' : 0 < Real.log (Cap.level n x) :=
    Real.log_pos (by exact_mod_cast (by have := hp.1;omega : 1 < Cap.level n x))
  have hn0 := Real.log_pos (by exact_mod_cast hn : (1:ℝ)<n)
  have hh := Real.log_le_log hp' (log_cap hn (by have := hp.1;omega : 1 ≤ Cap.level n x)).1
  rw [Real.log_mul hx'.ne' hn0.ne'] at hh
  refine (sum_le_sum_of_subset_of_nonneg (row_subset n t x) (fun _ _ _ => by positivity)).trans ?_
  rw [sum_sdiff_eq_sub hs,Real.log_div hx'.ne' ht.ne']
  linarith only [hh,hr,(abs_le.mp hp.2).2,(abs_le.mp hq.2).1]

#print axioms upper_recip

end ZwsAudit.Flip
end
