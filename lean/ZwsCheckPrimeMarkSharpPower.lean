import ZwsCheckPrimeMarkSharpCandidates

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

theorem sharp_power (g : Global) (ha : 0 < α) (hb : α ≤ 1/8) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∃ U : Finset ℕ, U ⊆ Windows.block X ∧
    (U.card:ℝ) ≤ K*(X:ℝ)^(1/2+5*α:ℝ)*log X^8 ∧
    ∀ n : ℕ, X ≤ n → n ≤ 2*X → Even n → n ∉ U →
      (∀ a b : ℕ, Piece n a b →
        (X:ℝ)^α * |exactPairs n a b - opportunity n a b| ≤ 20*capacityAt n) ∧
      (X:ℝ)^α * |centerDeficit n| ≤ 22*capacityAt n := by
  obtain ⟨K,hk,h⟩ := mesh_all g
  refine ⟨K,hk,?_⟩
  filter_upwards [h,logs_small 0 100 ha,eventually_ge_atTop 2] with X hX hr hx
  simp only [pow_zero,mul_one] at hr
  let s := ⌊(X:ℝ)^α⌋₊
  have hs : 100 ≤ s := Nat.le_floor (by simpa using hr)
  have hu : (s:ℝ) ≤ (X:ℝ)^α := Nat.floor_le (by positivity)
  have hp : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hv : (X:ℝ)^α ≤ 2*s := by
    have hf : (X:ℝ)^α < (s:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hf,show (1:ℝ) ≤ s by exact_mod_cast (by omega : 1 ≤ s)]
  obtain ⟨U,ht,hc,hi⟩ := hX s hs (hu.trans (Real.rpow_le_rpow_of_exponent_le hp hb))
  refine ⟨U,ht,hc.trans ?_,?_⟩
  · have h0 : 0 ≤ SparseMid.rate X := by unfold SparseMid.rate; positivity
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 5)
      (mul_nonneg hk.le h0)).trans_eq
    rw [SparseMid.rate,Real.sqrt_eq_rpow,Real.rpow_add (by positivity),← Real.rpow_mul_natCast (by positivity)]
    norm_num
    ring_nf
  intro n hn hn' ev ho
  have hm := hi n hn hn' ev ho
  refine ⟨fun a b hab => ?_,?_⟩
  · linarith only [hm.1 a b hab,mul_le_mul_of_nonneg_right hv
      (abs_nonneg (exactPairs n a b-opportunity n a b))]
  linarith only [hm.2,mul_le_mul_of_nonneg_right hv (abs_nonneg (centerDeficit n))]

#print axioms sharp_power

end ZwsAudit.PrimeMark
end
