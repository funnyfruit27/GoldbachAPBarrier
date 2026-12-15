import ZwsCheckOffsetSetup
import ZwsCheckOffsetRatio

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Offset
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def massPrime (n : ℕ) := Sieve.density (localMass n) (teeth n)
def massAll (n : ℕ) := base (teeth n)

theorem row_density (hn : 2 ≤ n) (ev : Even n) (hr : r ∈ active n)
    (hs : Cap.scale r ≤ 1+cost) (hc : Cap.closeProduct (teeth n) cost) :
    (r:ℝ)*localMass n r * massPrime n ≤ (1+cost)^2 * (sigma n * massAll n) := by
  obtain ⟨hp,_,_,hd⟩ := Cap.in_factors.mp hr
  have ht : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hh : (r:ℝ) * localMass n r = Cap.scale r := by
    rw [mass_prime _ hp,ite_eq_right (hp.coprime_iff_not_dvd.mp hd.symm),Cap.scale_single hp]
    field_simp
    ring
  have hu (p) (h : p ∈ teeth n) := (teeth_spec.mp h).2
  have h0 : 0 ≤ massPrime n := prod_nonneg fun p h =>
    sub_nonneg.mpr ((mass_bounds ev (hu p h)).2.1.trans (by norm_num))
  have h1 := density_ratio (by omega) ev hu hc
  have h2 := cost_pos
  rw [hh]
  refine (mul_le_mul hs h1 h0 (by positivity)).trans ?_
  unfold massAll
  exact le_of_eq (by ring)

theorem expected_cap (hn : 72 ≤ n) (ev : Even n) (hr : r ∈ active n)
    (hs : Cap.scale r ≤ 1+cost) (hc : Cap.closeProduct (teeth n) cost)
    (hu : log n * massAll n ≤ 250000) :
    (r:ℝ)*log n * ((1+2*Sieve.budget 50) *
      (expected (n/2) (5*n/8) * localMass n r * massPrime n) -
      sigma n * ((1-2*Sieve.budget 50) *
      (expected (n/2) (5*n/8) / r * massAll n))) ≤ 1/10000 * bench n := by
  have hb := Hinge.bench_pos hn ev
  have he : 0 ≤ expected (n/2) (5*n/8) := (div_nonneg (Nat.cast_nonneg n)
    (by norm_num : (0:ℝ) ≤ 9)).trans (mid_width hn)
  have hv : 0 ≤ massAll n := base_nonnegative (fun p h => (teeth_spec.mp h).2)
  have h0 : 0 ≤ Sieve.budget 50 := by unfold Sieve.budget;positivity
  have hl := Real.log_natCast_nonneg n
  have hp : (0:ℝ) < r := by exact_mod_cast (Cap.in_factors.mp hr).1.pos
  have h1 := mul_le_mul_of_nonneg_left (row_density (by omega) ev hr hs hc)
    (show 0 ≤ log n * (1+2*Sieve.budget 50)*expected (n/2) (5*n/8) by positivity)
  have eq : ((r:ℝ)*log n) * (sigma n * ((1-2*Sieve.budget 50) *
      (expected (n/2) (5*n/8) / r * massAll n))) =
      (1-2*Sieve.budget 50) * (log n * massAll n) * bench n := by
    rw [bench];field_simp
  have ht : (1+2*Sieve.budget 50)*(1+cost)^2 - (1-2*Sieve.budget 50) ≤ 3/10^10 := by
    unfold cost
    linarith only [allowance]
  have h2 := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ log n * massAll n * bench n by positivity)
  have h3 := mul_le_mul_of_nonneg_right hu hb.le
  rw [mul_sub,eq]
  rw [bench] at h2 h3 hb ⊢
  linarith only [h1,h2,h3,hb]

#print axioms row_density
#print axioms expected_cap

end ZwsAudit.Offset
end
