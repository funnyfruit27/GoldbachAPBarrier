import ZwsCheckTwinsFinite

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem both_rough (g : Global) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ i : ℕ, 20 ≤ i →
    ∀ a b, Piece n a b →
      |errorAt n a b - roughCell n (cut n i) a b| ≤
      allowance n j + C * capacityAt n / (2:ℝ)^i := by
  obtain ⟨C,hC,hc⟩ := controlled
  refine ⟨C,hC,?_⟩
  filter_upwards [ready_edges g (by norm_num : (0:ℝ) < 1/32),final_cost j,
    eventually_ge_atTop 4096,logNatTop.eventually (eventually_ge_atTop 1)]
    with n hh hp hn hl ev i hi a b hw
  obtain ⟨A,hA⟩ := build hn hl ev hc hC.le (by omega : 4 ≤ i)
  have he := hh ev (standard n) (standard_scale hn).ok a b hw
  have ha := relative (shallow_of_size hn hi hA) he
  exact (abs_sub_le ..).trans (add_le_add (ha.trans (hp a b hw))
    (finite_error hA (contained_all hw)))

theorem save_both (g : Global) (he : 0 < ε) :
    ∃ m : ℕ, 20 ≤ m ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ i : ℕ, m ≤ i →
    ∀ a b, Piece n a b →
      |errorAt n a b - roughCell n (cut n i) a b| ≤ ε * capacityAt n := by
  obtain ⟨C,hC,h⟩ := both_rough g 1
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2*C/ε) (by norm_num : (1:ℝ) < 2)
  refine ⟨max 20 m,le_max_left ..,?_⟩
  filter_upwards [h,logNatTop.eventually (eventually_ge_atTop (2/ε)),
    eventually_ge_atTop 2] with n hh hl hn ev i hi a b hw
  have hi' := le_trans (le_max_right ..) hi
  have hb := hm.le.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi')
  have hs : (n:ℝ) ≤ capacityAt n := le_mul_of_one_le_left (Nat.cast_nonneg _) (sigma_ge hn ev)
  have hv := capacity_nonneg hn ev
  have hx : 0 < log n := lt_of_lt_of_le (by positivity) hl
  have h1 : allowance n 1 ≤ ε * capacityAt n / 2 := by
    rw [allowance,pow_one,div_le_div_iff₀ hx (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hl) hv,hs]
  have h2 : C * capacityAt n / (2:ℝ)^i ≤ ε * capacityAt n / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hb) hv]
  exact (hh ev i (le_trans (le_max_left ..) hi) a b hw).trans
    ((add_le_add h1 h2).trans_eq (by ring))

#print axioms both_rough
#print axioms save_both

end ZwsAudit.Twins
end
