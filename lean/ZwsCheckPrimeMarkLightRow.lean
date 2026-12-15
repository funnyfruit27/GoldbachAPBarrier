import ZwsCheckPrimeMarkScarce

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

def softAt (n r l : ℕ) :=
  softened n r (start n/r) (stop n/r) (primaryLevel l) (gateAt l)

lemma soft_row (hg : GoodTheta C) (hc : 0 ≤ C) (_hK : 0 < T)
    (hn : 2 ≤ n) (ev : Even n) (hL : 1 ≤ log n) (hl : 32 ≤ l)
    (hy : 65536 ≤ cut n 6) (hz : 2 ≤ baseCut n l) (hr : r ∈ growers n)
    (h0 : 2*C*log n^3 ≤ cut n 6)
    (hh : faintScale n (primaryLevel l) (gateAt l) ≤ T*2^(12*l)*sigma n) :
    (r:ℝ)*log n*softAt n r l ≤ (2*T+1)*2^(12*l)*capacityAt n := by
  obtain ⟨hp,ht,_,hu,hb⟩ := grower_scale (j:=6) hy le_rfl hr
  obtain ⟨ha,hab,hb',_⟩ := division_plot hp hb
  have hw := soft_sieve hg hc hL ev hp (hp.two_le.trans ha) hab hb'
    (gate_below hl) hz ht (ht.le.trans ha) (gate_fourteen l)
  have hv := error_charge (i:=0) hc (by omega) hn ev hu le_rfl
    (by simpa only [pow_zero,one_mul] using h0)
  rw [pow_zero,div_one] at hv
  have hs := faint_nn ev (primaryLevel l) (gateAt l)
  have hx := mul_le_mul_of_nonneg_right (row_width hp hb).2 (mul_nonneg (log_nn n) hs)
  have ht' := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)
  have hm := capacity_nonneg hn ev
  have h1 := le_mul_of_one_le_left hm (one_le_pow₀ (n:=12*l) (by norm_num : (1:ℝ) ≤ 2))
  refine (mul_le_mul_of_nonneg_left hw (mul_nonneg (Nat.cast_nonneg r) (log_nn n))).trans ?_
  unfold capacityAt faintScale at *
  linarith only [ht',h1,hx,hv]

theorem scarce_row (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 32 ≤ l → ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ growers n,
      (r:ℝ)*(scarce n (primaryLevel l) (gateAt l) l r).card * log n^2 ≤
        C*2^(14*l)*capacityAt n := by
  obtain ⟨C,hC,hg⟩ := theta_row g
  obtain ⟨K,hK,h⟩ := faint_upper
  refine ⟨4*(2*K+1),by positivity,?_⟩
  intro l hl
  filter_upwards [h l hl,cut_ge_nat 6 65536,cut_ge_nat (gateAt l) 2,
    cut_large 6 3 (2*C),eventually_ge_atTop 2,logNatTop.eventually (eventually_ge_atTop 1)]
    with n ha hy hz hx hn hL ev r hr
  obtain ⟨hp,_,_,_,hb⟩ := grower_scale (j:=6) hy le_rfl hr
  have hw := soft_row hg hC.le hK hn ev hL hl hy hz hr hx (ha ev)
  have ht := scarce_each hp hb (primaryLevel l) (gateAt l) l
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg r)).trans ?_
  rw [show 14*l=2*l+12*l by omega,pow_add,pow_mul]
  rw [show (2:ℝ)^2=4 by norm_num]
  unfold softAt softened at hw
  unfold softened
  linarith only [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (4:ℝ)^l)]

#print axioms soft_row
#print axioms scarce_row

end ZwsAudit.PrimeMark
end
