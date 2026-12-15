import ZwsCheckZeroEntry
import ZwsCheckZeroKernel

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem ap_model_eq (n a b e Q : ℕ) :
    AP n (Ioc a b) (model n Q) e =
      combine Q (fun d => mob d * d * (places n a b e d).card) := by
  rw [AP]
  have h := model_sum n Q ((Ioc a b).filter (fun p => e ∣ n-p)) (fun _ => 1) id
  simp only [one_mul,id_eq] at h
  rw [h]
  apply congrArg (combine Q)
  funext d
  have he : (((Ioc a b).filter fun p => e ∣ n-p).filter fun p => p.Coprime n ∧ d ∣ p) =
      places n a b e d := by
    ext p
    simp only [mem_filter,places]
    tauto
  simp only [bit,← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]

theorem ap_entry (hw : Window n a b) (he : 1 ≤ e) (hc : e.Coprime n)
    (hd : 1 ≤ d) (hx : d ≤ Q) :
    |mob d * d * (places n a b e d).card - density n a b e * clean (n*e) d| ≤
      (Q:ℝ) * (n.divisors.card * 2) := by
  by_cases hu : d.Coprime (n*e)
  · have hm : (0:ℝ) < d := by exact_mod_cast hd
    rw [clean,ite_eq_left hu,show density n a b e * mob d =
      mob d * d * (density n a b e / d) by field_simp,
      ← mul_sub,abs_mul]
    exact mul_le_mul (by
      rw [abs_mul,Nat.abs_cast]
      exact (mul_le_of_le_one_left (by positivity) (mob_le d)).trans (Nat.cast_le.mpr hx))
      (places_good hw he hc hd hu) (abs_nonneg _) (by positivity)
  rw [clean,ite_eq_right hu,places_bad hw hu,card_empty,Nat.cast_zero,mul_zero,mul_zero,sub_zero,abs_zero]
  positivity

theorem ap_core (hw : Window n a b) (he : 1 ≤ e) (hc : e.Coprime n) (Q : ℕ) :
    |AP n (Ioc a b) (model n Q) e - density n a b e * combine Q (clean (n*e))| ≤
      2 * (Q:ℝ)^3 * n.divisors.card := by
  rw [ap_model_eq,combine_smul,combine_sub]
  refine (combine_bound (by positivity : 0 ≤ (Q:ℝ) * (n.divisors.card * 2)) ?_).trans
    (le_of_eq (by ring))
  intro d hd
  exact ap_entry hw he hc (mem_Icc.mp hd).1 (mem_Icc.mp hd).2

theorem ap_model_bad (hw : Window n a b) (hc : ¬e.Coprime n) (Q : ℕ) :
    AP n (Ioc a b) (model n Q) e = 0 := by
  refine sum_eq_zero fun p hp => model_off _ fun h => ?_
  obtain ⟨hi,hd⟩ := mem_filter.mp hp
  exact hc ((complement_good h ((mem_Ioc.mp hi).2.trans hw.ab.2.2)).of_dvd_left hd)

theorem full_density (hn : 1 ≤ n) (he : 1 ≤ e) (hc : e.Coprime n) (a b : ℕ) :
    density n a b e * ((↑(n*e:ℕ):ℝ)/(n*e).totient) = expected a b * localMass n e := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have hm : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  rw [density,localMass,ite_eq_left hc.symm,Nat.totient_mul hc.symm,Nat.cast_mul,Nat.cast_mul]
  field_simp

#print axioms ap_core
#print axioms full_density
#print axioms ap_model_bad

end ZwsAudit.Zero
end
