import ZwsCheckPrimeMarkMidPrice

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def midAt (n r l : ℕ) :=
  softened n r (start n/r) (stop n/r) (primaryLevel l) (midLevel l)

lemma middle_row (hg : GoodTheta C) (hc : 0 ≤ C) (_hK : 0 < T)
    (hn : 2 ≤ n) (ev : Even n) (hL : 1 ≤ log n) (hl : 64 ≤ l)
    (hy : 65536 ≤ cut n 6) (hz : 2 ≤ rightCut n l) (hr : r ∈ growers n)
    (h0 : 2*C*log n^3 ≤ cut n 6)
    (hh : faintScale n (primaryLevel l) (midLevel l) ≤ T*2^(midPower l)*sigma n) :
    (r:ℝ)*log n*midAt n r l ≤ (2*T+1)*2^(midPower l)*capacityAt n := by
  obtain ⟨hp,ht,_,hu,hb⟩ := grower_scale (j:=6) hy le_rfl hr
  obtain ⟨ha,hab,hb',_⟩ := division_plot hp hb
  have hw := soft_sieve hg hc hL ev hp (hp.two_le.trans ha) hab hb'
    (mid_le l) hz ht (ht.le.trans ha) (mid_ge hl)
  have hv := error_charge (i:=0) hc (by omega) hn ev hu le_rfl
    (by simpa only [pow_zero,one_mul] using h0)
  rw [pow_zero,div_one] at hv
  have hs := faint_nn ev (primaryLevel l) (midLevel l)
  have hx := mul_le_mul_of_nonneg_right (row_width hp hb).2 (mul_nonneg (log_nn n) hs)
  have ht' := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)
  have hm := capacity_nonneg hn ev
  have h1 := le_mul_of_one_le_left hm (one_le_pow₀ (n:=midPower l) (by norm_num : (1:ℝ) ≤ 2))
  refine (mul_le_mul_of_nonneg_left hw (mul_nonneg (Nat.cast_nonneg r) (log_nn n))).trans ?_
  unfold capacityAt faintScale at *
  linarith only [ht',h1,hx,hv]

theorem sparse_row (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 64 ≤ l → ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ growers n,
      (r:ℝ)*(scarce n (primaryLevel l) (midLevel l) (quota l) r).card * log n^2 ≤
        C*2^(sparsePower l)*capacityAt n := by
  obtain ⟨C,hC,hg⟩ := theta_row g
  obtain ⟨K,hK,h⟩ := mid_upper
  refine ⟨4*(2*K+1),by positivity,?_⟩
  intro l hl
  filter_upwards [h l hl,cut_ge_nat 6 65536,cut_ge_nat (midLevel l) 2,
    cut_large 6 3 (2*C),eventually_ge_atTop 2,logNatTop.eventually (eventually_ge_atTop 1)]
    with n ha hy hz hx hn hL ev r hr
  obtain ⟨hp,_,_,_,hb⟩ := grower_scale (j:=6) hy le_rfl hr
  have hw := middle_row hg hC.le hK hn ev hL hl hy hz hr hx (ha ev)
  have ht := scarce_each hp hb (primaryLevel l) (midLevel l) (quota l)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg r)).trans ?_
  rw [sparse_arith,pow_add,pow_mul]
  rw [show (2:ℝ)^2=4 by norm_num]
  unfold midAt softened at hw
  unfold softened
  linarith only [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (4:ℝ)^quota l)]

theorem sparse_full (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 64 ≤ l → ∀ᶠ n : ℕ in atTop, Even n → ∀ U ⊆ growers n,
      (loose n (primaryLevel l) (midLevel l) (quota l) U).card * log n^2 ≤
        C*2^(sparsePower l)*capacityAt n*tiltMass n U := by
  obtain ⟨C,hC,h⟩ := sparse_row g
  refine ⟨C,hC,?_⟩
  intro l hl
  filter_upwards [h l hl,cut_ge_nat 6 65536,eventually_ge_atTop 2,
    logNatTop.eventually (eventually_gt_atTop 0)] with n ha hy hn hL ev U hu
  have hs := capacity_nonneg hn ev
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tilt_lower hL hy hu) (by positivity))
  have ht : ((loose n (primaryLevel l) (midLevel l) (quota l) U).card:ℝ) ≤
      ∑ r ∈ U, ((scarce n (primaryLevel l) (midLevel l) (quota l) r).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  refine (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans ?_
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hp := (grower_scale (j:=6) hy le_rfl (hu hr)).1
  rw [← div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast hp.pos : 0 < (r:ℝ))]
  exact le_trans (le_of_eq (by ring)) (ha ev _ (hu hr))

#print axioms middle_row
#print axioms sparse_row
#print axioms sparse_full

end ZwsAudit.PrimeMark
end
