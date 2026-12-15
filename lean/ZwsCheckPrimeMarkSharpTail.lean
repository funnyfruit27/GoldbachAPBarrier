import ZwsCheckPrimeMarkSharpRow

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

lemma tail_budget : ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X ≤ n → n ≤ 2*X → Even n →
    ∀ S : ℝ, 0 ≤ S → S ≤ (X:ℝ)^(1/8:ℝ) →
    S * |truncSigma n (SparseMid.level X) - sigma n| ≤ 1 := by
  obtain ⟨K,hk,hu⟩ := series_bound (by norm_num : (0:ℝ)<1/64)
  filter_upwards [level_lower,SparseMid.params 1,logs_small 0 K (by norm_num : (0:ℝ)<1/64)]
    with X hl p hr
  intro n hn hn' he S hs hS
  have hx := p.big
  have hq := p.two
  have hq' := p.low
  have hp : (0:ℝ) < X := by positivity
  have h2 : (n:ℝ) ≤ (X:ℝ)^2 := by
    have : n ≤ X^2 := hn'.trans (by rw [sq]; exact Nat.mul_le_mul_right X (by omega))
    exact_mod_cast this
  have hv := hu (n:=n) (X:=SparseMid.level X) (by omega) he (by omega) (by omega)
  have hk' : K ≤ (n:ℝ)^(1/64:ℝ) := by
    simp only [pow_zero,mul_one] at hr
    exact hr.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num))
  have hx' : (n:ℝ)^(1/64:ℝ)*(n:ℝ)^(1/64:ℝ) ≤ (X:ℝ)^(1/16:ℝ) := by
    rw [←Real.rpow_add (Nat.cast_pos.mpr (by omega) : (0:ℝ)<n)]
    apply (Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0:ℝ)≤1/64+1/64)).trans_eq
    rw [← Real.rpow_natCast _ 2,←Real.rpow_mul hp.le]
    norm_num
  apply le_of_mul_le_mul_right _ (show 0 < (SparseMid.level X:ℝ) by positivity)
  rw [mul_assoc,one_mul]
  calc
    _ ≤ S*((n:ℝ)^(1/64:ℝ)*(n:ℝ)^(1/64:ℝ)) :=
      mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right hk' (by positivity))) hs
    _ ≤ (X:ℝ)^(1/8:ℝ)*(X:ℝ)^(1/16:ℝ) := mul_le_mul hS hx' (by positivity) (by positivity)
    _ ≤ _ := by rw [←Real.rpow_add hp,show (1/8:ℝ)+1/16=3/16 by norm_num];exact hl

lemma frame_budget (g : Global) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X ≤ n → n ≤ 2*X → ∀ a b : ℕ, Frame n a b →
    ∀ S : ℝ, 0 ≤ S → S ≤ (X:ℝ)^(1/8:ℝ) →
      S * |∑ p ∈ Ioc a b, leftDiff n (SparseMid.level X) p| ≤ n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (row_budget g)
  filter_upwards [eventually_ge_atTop N,SparseMid.params 1] with X h p
  intro n hn _ a b hw S hs hS
  have := p.low
  have := hw.lower
  exact hN n (h.trans hn) a b _ hw (by omega) (level_upper p.log1 hn) S hs
    (hS.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num)))

#print axioms tail_budget
#print axioms frame_budget

end ZwsAudit.PrimeMark
end
