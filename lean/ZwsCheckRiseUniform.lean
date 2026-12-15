import ZwsCheckCapMertens

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Rise
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Hinge
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

open ZwsAudit.Cap

def reciprocal (m : ℕ) := ∑ p ∈ primesTo m, (p:ℝ)⁻¹

theorem mertens_global :
    ∃ M C : ℝ, 0 < C ∧ ∀ d : ℕ, 3 ≤ d →
      |reciprocal d - (Real.log (Real.log d) + M)| ≤ C := by
  obtain ⟨M,_,C,hC,_,h⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨M,C/Real.log 3,by positivity, fun d hd => ?_⟩
  refine le_trans ?_ (div_le_div_of_nonneg_left hC.le h3 (Real.log_le_log
    (by norm_num : (0:ℝ) < 3) (Nat.ofNat_le_cast.mpr hd)))
  refine le_trans (le_of_eq ?_) (h d hd).2.1
  simp only [one_div,reciprocal,primesTo,Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.filter_eq]

theorem log_clip (hn : 3 ≤ n) (ht : 0 < t) :
    Real.log t + Real.log (Real.log n) ≤ Real.log 2 + Real.log (Real.log (max 3 (Cap.level n t) : ℕ)) := by
  let q := max 3 (Cap.level n t)
  have hq : 3 ≤ q := le_max_left _ _
  have hl := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1:ℝ)<n)
  have hd := Real.log_pos (by exact_mod_cast (by omega : 1 < q) : (1:ℝ)<q)
  have h1 : 1 ≤ Cap.level n t := (Nat.le_floor_iff (by positivity)).mpr
    (by simpa using Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n) : (1:ℝ) ≤ n) ht.le)
  have h2 := (log_cap (by omega : 1 < n) h1).2
  have h3 := Real.log_le_log (by exact_mod_cast h1 : (0:ℝ)<Cap.level n t)
    (Nat.cast_le.mpr (show Cap.level n t ≤ q from le_max_right _ _))
  have h4 := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ q by exact_mod_cast (show 2 ≤ q by omega))
  rw [← Real.log_mul ht.ne' hl.ne',← Real.log_mul (by norm_num : (2:ℝ)≠0) hd.ne']
  exact Real.log_le_log (by positivity) (show t*Real.log n ≤ 2*Real.log q by linarith)

theorem reciprocal_cost :
    ∃ K : ℝ, ∀ (n : ℕ), 3 ≤ n → ∀ (t : ℝ), 0 < t →
      reciprocal n - reciprocal (Cap.level n t) ≤ K - Real.log t := by
  obtain ⟨M,C,_,h⟩ := mertens_global
  refine ⟨2*C + Real.log 2 + reciprocal 3,fun n hn t ht => ?_⟩
  let q := max 3 (Cap.level n t)
  have hq := h q (le_max_left _ _)
  have h1 : reciprocal q ≤ reciprocal 3 + reciprocal (Cap.level n t) := by
    have hh (d : ℕ) : 0 ≤ reciprocal d := sum_nonneg fun _ _ => by positivity
    unfold q
    rcases le_total (Cap.level n t) 3 with hle|hle
    · rw [max_eq_left hle];exact le_add_of_nonneg_right (hh _)
    rw [max_eq_right hle];exact le_add_of_nonneg_left (hh _)
  have h2 := log_clip hn ht
  unfold q at *
  linarith only [(abs_le.mp (h n hn)).2,(abs_le.mp hq).1,h1,h2]

#print axioms reciprocal_cost

end ZwsAudit.Rise
end
