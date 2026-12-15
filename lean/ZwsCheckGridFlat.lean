import ZwsCheckGridSetup

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Grid
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap ZwsAudit.Box
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {f g z : Fin k → ℕ} {D₀ : ℝ}

def pay (n m : ℕ) := if n/2 < n-m then theta (n-m) else 0

theorem pay_nn (n m : ℕ) : 0 ≤ pay n m := by
  unfold pay theta
  split_ifs <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl

theorem represented (n : ℕ) (D₀ : ℝ) (z : Fin k → ℕ) :
    reflected n (n/2) (lo D₀ z) (hi D₀ z) =
      ∑ f ∈ cell D₀ z, logs f * pay n (Box.val f) := by
  rw [reflected,selected,sum_filter]
  refine sum_congr rfl fun f _ => ?_
  unfold pay theta logWeight
  split_ifs <;> first | rfl | simp_all

theorem one_le_logs (hs : Fits n (lo D₀ z) (hi D₀ z)) (hf : f ∈ cell D₀ z) :
    1 ≤ logs f := by
  apply one_le_prod₀
  intro i _
  have hx := (hs.start i).trans_lt (in_tuples.mp hf i).1
  have hh : (3:ℝ) ≤ f i := by exact_mod_cast (by omega : 3 ≤ f i)
  exact (Real.le_log_iff_exp_le (by linarith : 0 < (f i:ℝ))).mpr
    (by linarith [Real.exp_one_lt_d9])

theorem comparable (hh : Range n j D₀ ε) (hs : Fits n (lo D₀ z) (hi D₀ z))
    (hf : f ∈ cell D₀ z) (hg : g ∈ cell D₀ z) :
    logs f ≤ (1+ε)*logs g := by
  have h1 := (cell_iff hh.dp).mp hf
  have h2 := (cell_iff hh.dp).mp hg
  have he := h1.2.trans h2.2.symm
  have hc := penalty hs hh.pos (by linarith [hh.large]) hh.room
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (logs_nn g))
  rw [logs,logs,← card_univ,← prod_const,← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => Real.log_natCast_nonneg _) fun i _ =>
    logs_close (by linarith [hh.large]) hh.fine (h2.1 i).two_le (congrFun he i)

theorem flatten (hh : Range n j D₀ ε) (he : Estimate n j t δ c) (hy : Cap.level n t ≤ n/2)
    (hz : f ∈ cell D₀ z) (hm : High n j (Box.val f)) (hc : 0 ≤ c) (hn : 2 ≤ n)
    (ev : Even n) :
    (∑ g ∈ cell D₀ z, pay n (Box.val g)) ≤
      (cell D₀ z).card * ((1+ε)*sigma n*c) + (n:ℝ)^(1-δ) := by
  obtain ⟨hp,rfl⟩ := (cell_iff hh.dp).mp hz
  obtain ⟨hs,ht⟩ := fits_cell hh hp hm
  let C := cell D₀ (key D₀ f)
  obtain ⟨q,hq,hmin⟩ := exists_min_image C logs ⟨f,hz⟩
  have hl := one_le_logs hs hq
  have hv : Box.size (lo D₀ (key D₀ f)) (hi D₀ (key D₀ f)) ≤ C.card * ((1+ε)*logs q) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun g hg => comparable hh hs hg hq
  have hsp := zero_le_one.trans (sigma_ge hn ev)
  have hb := he _ _ _ hs ht _ hy
  rw [represented] at hb
  rw [← mul_le_mul_iff_right₀ (zero_lt_one.trans_le hl),mul_sum,mul_add]
  refine (sum_le_sum (fun g hg => mul_le_mul_of_nonneg_right (hmin g hg)
    (pay_nn n (Box.val g)))).trans (hb.trans (add_le_add ?_ (le_mul_of_one_le_left
    (by positivity) hl)))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hsp) hc).trans_eq
    (by unfold C;ring)

#print axioms comparable
#print axioms flatten

end ZwsAudit.Grid
end
