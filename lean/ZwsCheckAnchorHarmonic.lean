import ZwsCheckAnchorBucket
import ZwsCheckFlipHarmonic

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Anchor
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Gate ZwsAudit.Zero ZwsAudit.Balance
open ZwsAudit.Cap
open scoped Topology
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def harmonic (S : Finset ℕ) := ∑ r ∈ S, (r:ℝ)⁻¹

def edge (n : ℕ) := (bases n).filter fun (r:ℕ) => (r:ℝ) ≤ (n:ℝ)^(17/100:ℝ)

def tail (n : ℕ) := (bases n).filter fun (r:ℕ) => (n:ℝ)^(17/100:ℝ) < r

def high (n : ℕ) := (tail n).filter fun (r:ℕ) => 1/10 * bench n < (r:ℝ) * bias n r

def energy (n : ℕ) := ∑ r ∈ bases n, (r:ℝ)*gain n r^2

lemma harm_le (h : U ⊆ V) : harmonic U ≤ harmonic V :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

theorem harmonic_bound :
    ∀ᶠ n : ℕ in atTop, harmonic (bases n) ≤ 11/10 ∧ harmonic (edge n) ≤ 201/10000 := by
  filter_upwards [Flip.upper_recip (by norm_num : (0:ℝ)<1/6) (by norm_num : (1/6:ℝ)≤1/2)
      (by norm_num : (0:ℝ)<1/1000),
    Flip.upper_recip (by norm_num : (0:ℝ)<1/6) (by norm_num : (1/6:ℝ)≤17/100)
      (by norm_num : (0:ℝ)<1/10000)]
    with n h1 h2
  have he : edge n ⊆ factorsAt n (1/6) (17/100) := by
    intro r hr
    obtain ⟨h,hs⟩ := mem_filter.mp hr
    obtain ⟨hp,ht,_,hd⟩ := in_factors.mp h
    exact in_factors.mpr ⟨hp,ht,hs,hd⟩
  constructor
  · refine h1.trans ?_
    rw [show (1/2:ℝ)/(1/6)=3 by norm_num]
    linarith only [Real.log_three_lt_d9]
  · refine (harm_le he).trans (h2.trans ?_)
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(17/100)/(1/6))]

lemma scaled_sum (h : U ⊆ bases n) (hc : ∀ r ∈ U, (r:ℝ) * gain n r ≤ T) :
    ∑ r ∈ U, gain n r ≤ T * harmonic U := by
  rw [harmonic,mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hp : (0:ℝ) < r := by exact_mod_cast (in_factors.mp (h hr)).1.pos
  rw [← div_eq_mul_inv,le_div_iff₀ hp,mul_comm]
  exact hc r hr

theorem energy_inequality (hn : 8 ≤ n) (ev : Even n) (hb : 0 < bench n) :
    3/5 * bench n * drift n ≤ energy n + 9/100 * bench n ^ 2 * harmonic (bases n) := by
  refine (mul_le_mul_of_nonneg_left (total_gain hn ev) (by positivity :
    0 ≤ 3/5 * bench n)).trans ?_
  rw [energy,harmonic,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  have hp : (0:ℝ) < r := by exact_mod_cast (in_factors.mp hr).1.pos
  rw [← div_eq_mul_inv]
  field_simp
  nlinarith only [sq_nonneg ((r:ℝ)*gain n r-3/10 * bench n)]

theorem energy_lower (hn : 72 ≤ n) (ev : Even n) (hh : harmonic (bases n) ≤ 11/10)
    (hd : 329/1000 * bench n < drift n) :
    123/1250 * bench n ^ 2 < energy n := by
  have hb := Hinge.bench_pos hn ev
  linarith only [energy_inequality (by omega) ev hb,
    mul_lt_mul_of_pos_left hd hb,mul_le_mul_of_nonneg_left hh (sq_nonneg (bench n))]

#print axioms harmonic_bound
#print axioms scaled_sum
#print axioms energy_inequality
#print axioms energy_lower

end ZwsAudit.Anchor
end
