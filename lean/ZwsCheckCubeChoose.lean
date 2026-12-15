import ZwsCheckCubeNet
import ZwsCheckCubeRough

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open ZwsAudit.Shell
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma scale {C : ℝ} (h : 0 < C) :
    ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ 36 * cubic * C * sqrt T ≤ 1/2000 := by
  have hc := cubic_pos
  let u : ℝ := min 1 ((1/2000)/(36*cubic*C))
  have hu : 0 < u := lt_min (by norm_num) (by positivity)
  have hu1 : u ≤ 1 := min_le_left _ _
  refine ⟨u^2, by positivity,by nlinarith,?_⟩
  rw [Real.sqrt_sq hu.le,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)

theorem shave :
    ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧
      ∀ᶠ n : ℕ in atTop, Even n → ∀ U ⊆ field n,
      (∀ p ∈ U, ¬clean n T (n-p)) → drift n U ≤ 1/2000 * bench n := by
  obtain ⟨C,hC,h⟩ := Cube.total
  obtain ⟨T,hT,hT1,hc⟩ := scale hC
  refine ⟨T,hT,hT1,?_⟩
  filter_upwards [h,whole_window,Shell.wide,eventually_ge_atTop 72] with n he hw hr hn ev U hs hU
  have h1 := tiny_drift (hw ev).1 hr hs hU
  have h2 := he ev T
  have h3 := Hinge.sigma_budget hn ev
  have h4 := Hinge.bench_pos hn ev
  have h5 := cubic_pos
  refine h1.trans ((mul_le_mul_of_nonneg_left h2
    (by positivity : (0:ℝ) ≤ 4*cubic)).trans ?_)
  calc
    _ = 4*cubic*C*sqrt T * (sigma n*n) := by ring
    _ ≤ 4*cubic*C*sqrt T * (9 * bench n) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hc h4.le]

#print axioms scale
#print axioms shave

end ZwsAudit.Cube
end
