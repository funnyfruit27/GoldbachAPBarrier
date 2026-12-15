import ZwsCheckZeroSlopeCost
import ZwsCheckZeroPointwise
import ZwsCheckZeroExchange

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def ideal (n a b u r : ℕ) : ℝ :=
  if r.Coprime n then width n a b u r * goldbachBinarySingularSeries (n*r) else 0

theorem approximate_form (hw : Window n a b) (hr : 1 ≤ r) (hh : r ≤ n/u)
    (hc : r.Coprime n) (hQu : Q ≤ u) (h : GoodTheta K) (hK : 0 ≤ K)
    (hu : 2 ≤ u) (hl : 1 ≤ Real.log u) :
    |row n a b u r (model n Q) Λ - width n a b u r * combine Q (primeClean (n*r))| ≤
      (Q:ℝ)^3 * lineCost n r K := by
  have he : row n a b u r (model n Q) Λ =
    combine Q (fun d => mob d * d * line n a b u r d Λ) := by
    unfold row line
    rw [← model_sum n Q (zone n a b u r) (fun s => Λ s) (fun s => n-r*s)]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [he,combine_smul,combine_sub]
  refine (combine_bound (by unfold lineCost; positivity : 0 ≤ Q * lineCost n r K) ?_).trans
    (le_of_eq (by ring))
  intro d hd
  exact line_ready hw hr hh hc (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 hQu h hK hu hl

theorem no_slope (hw : Window n a b) (hr : 1 ≤ r) (h : ¬ r.Coprime n) (Q u : ℕ) :
    row n a b u r (model n Q) Λ = 0 := by
  refine sum_eq_zero fun s hs => ?_
  have hs' := ((in_zone hw hr).mp hs).2.1
  have ht : ¬(n-r*s).Coprime n := by
    intro ha
    have hb := complement_good ha (Nat.sub_le n (r*s))
    rw [Nat.sub_sub_self hs'] at hb
    exact h (Nat.coprime_mul_iff_left.mp hb).1
  rw [model_off Q ht,zero_mul]

theorem one_form (hw : Window n a b) (hr : 1 ≤ r) (hh : r ≤ n/u)
    (hz : Restrict n y) (hQ : 1 ≤ Q) (hQu : Q ≤ u) (h : GoodTheta K) (hK : 0 ≤ K)
    (hu : 2 ≤ u) (hl : 1 ≤ Real.log u) :
    |row n a b u r (model n Q) Λ - ideal n a b u r| ≤
      (Q:ℝ)^3 * lineCost n r K + ((n:ℝ)/r) * ((y * cap) / (Q:ℝ)^(1/8:ℝ)) := by
  have hy := zero_le_one.trans hz.large
  have ht := cap_nn
  by_cases hc : r.Coprime n
  · rw [ideal,ite_eq_left hc]
    refine (abs_sub_le _ _ _).trans (add_le_add (approximate_form hw hr hh hc hQu h hK hu hl) ?_)
    have h1 := Nat.mul_pos hz.pos hr
    have h2 : n*r ≤ n^2 := by
      rw [pow_two]; exact Nat.mul_le_mul_left n (hh.trans (Nat.div_le_self _ _))
    have hm := (binary_remainder h1 Q).trans
      (mul_le_mul_of_nonneg_right (hz.count (n*r) h1 h2) ht)
    have hq : (0:ℝ) < Q := by exact_mod_cast hQ
    rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ width n a b u r by unfold width; positivity)]
    exact mul_le_mul (width_le _ _ _ _ _) ((le_div_iff₀' (by positivity)).mpr hm)
      (abs_nonneg _) (by positivity)
  rw [no_slope hw hr hc,ideal,ite_eq_right hc,sub_zero,abs_zero]
  unfold lineCost
  positivity

#print axioms approximate_form
#print axioms one_form

end ZwsAudit.Zero
end
