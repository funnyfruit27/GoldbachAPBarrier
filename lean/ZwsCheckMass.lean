import ZwsCheckOverlap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! The variables and normalizations of the published Li–Liu task. -/

open MeasureTheory

def twin (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ) - 1)^2 else 1
def sigma (N : ℕ) : ℝ := 2 * (∏' p : ℕ, twin p) *
  ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
def rho (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then Real.exp (-1 / (u*(1-u))) else 0
def theta (p : ℕ) : ℝ := if p.Prime then Real.log p else 0
def k (N : ℕ) : ℕ := max 1 ⌊(Real.log N)^2⌋₊
def mass : ℝ := ∫ u : ℝ, rho u ^ 2
def central (N : ℕ) := (Finset.Ico 1 N).filter (fun m : ℕ =>
  (m : ℝ) / N ∈ Set.Icc (3 / 8 : ℝ) (5 / 8))
def centralMass (N : ℕ) : ℝ := (∑ m ∈ central N,theta m * theta (N-m)) / N
def threshold (N : ℕ) : ℝ := mass * sigma N / (32 * (k N : ℝ))

theorem twin_bounds (p : ℕ) : 0 ≤ twin p ∧ twin p ≤ 1 := by
  unfold twin
  split
  · rename_i u
    have z : (3:ℝ) ≤ p := by exact_mod_cast u.2
    have e₁ : (1:ℝ) ≤ ((p:ℝ)-1)^2 := one_le_pow₀ (by linarith)
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith)),
      sub_le_self _ (by positivity)⟩
  · norm_num

theorem twin_converges : Multipliable twin := by
  let f (s : Finset ℕ) := ∏ p ∈ s, twin p
  have h : Antitone f := fun s t u => prod_le_prod_of_subset_of_le_one₀ u
    (fun p _ => (twin_bounds p).1) (fun p _ _ => (twin_bounds p).2)
  have v : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨u,rfl⟩
    exact prod_nonneg fun p _ => (twin_bounds p).1
  exact ⟨_,show HasProd twin (⨅ s, f s) from tendsto_atTop_ciInf h v⟩

theorem coincide (i : ℕ) : twin (i+3) = baseFactor i := by
  have u : 2 < i+3 := by omega
  simp only [twin,baseFactor,u,and_true,Nat.cast_add,Nat.cast_ofNat,
    show (i:ℝ)+3-1=i+2 by ring]

theorem product_eq : (∏' p : ℕ, twin p) = primeProduct := by
  have t : Tendsto (fun n : ℕ => n+3) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => Nat.le_add_right n 3) tendsto_id
  have h := twin_converges.tendsto_prod_tprod_nat.comp t
  refine tendsto_nhds_unique h (primeProduct_limit.congr' ?_)
  filter_upwards with n
  change initialProduct n = ∏ p ∈ range (n+3), twin p
  rw [Nat.add_comm n 3,prod_range_add]
  have k₀ : (∏ p ∈ range 3, twin p) = 1 :=
    prod_eq_one (fun p hp => ite_eq_right (fun hx => by have := mem_range.mp hp;omega))
  rw [k₀,one_mul]
  exact prod_congr rfl fun i _ => by rw [Nat.add_comm 3 i,coincide]

theorem sigma_eq (N : ℕ) : sigma N = singularSeries N := by
  rw [sigma,product_eq];rfl

theorem bump_bound (x : ℝ) : rho x ^ 2 ≤ Real.exp (-8) := by
  unfold rho
  split
  · rename_i u
    have h : 0 < x*(1-x) := mul_pos u.1 (by linarith [u.2])
    have z : -1/(x*(1-x)) ≤ -4 := (div_le_iff₀ h).mpr (by nlinarith [sq_nonneg (2*x-1)])
    rw [sq,←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [zero_pow (by decide : 2 ≠ 0)]; exact (Real.exp_pos _).le

theorem mass_upper : mass ≤ (34:ℝ)/100000 := by
  have h : (2.718:ℝ) ≤ Real.exp 1 := (by norm_num : (2.718:ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have k₁ : Real.exp (-8) ≤ (34:ℝ)/100000 := by
    rw [Real.exp_neg,←one_div,div_le_iff₀ (Real.exp_pos _)]
    have m := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.718) h 8
    rw [← Real.exp_nat_mul] at m
    norm_num at m
    linarith
  let f := (Set.Ioo (0:ℝ) 1).indicator (fun _ => Real.exp (-8))
  have z : Integrable f volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp [Real.volume_Ioo]))
  have w : mass ≤ ∫ u : ℝ, f u := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) z
      (Eventually.of_forall (fun u => ?_))
    change rho u ^ 2 ≤ f u
    by_cases e₁ : u ∈ Set.Ioo (0:ℝ) 1
    · simpa only [f,Set.indicator_of_mem e₁] using bump_bound u
    · rw [show f u = 0 from Set.indicator_of_notMem e₁ _,rho,
          ite_eq_right (show ¬(0<u ∧ u<1) from e₁)]
      norm_num
  have e₁ : (∫ u : ℝ, f u) = Real.exp (-8) := by
    simp [f,integral_indicator measurableSet_Ioo,Real.volume_real_Ioo]
  exact w.trans (e₁.le.trans k₁)

#print axioms product_eq
#print axioms sigma_eq
#print axioms mass_upper

end ZwsAudit
end
