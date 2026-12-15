import ZwsCheckPrimeMarkToneError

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

structure CloseTables (U : Finset ℕ) (Q r b : ℕ) (u v : ℕ → ℝ) : Prop where
  bounds : ∀ x, u x ∈ Set.Icc (0:ℝ) 2 ∧ v x ∈ Set.Icc (0:ℝ) 2
  total : (∑ x ∈ U, u x) = U.card ∧ (∑ x ∈ U, v x) = U.card
  gap : (b:ℝ) ≤ ∑ x ∈ U, |u x - v x|
  tested : ∀ B : GridRead Q, (∀ t, |B.test t| ≤ 1) →
    |(∑ x ∈ U, u x * B.val x) - ∑ x ∈ U, v x * B.val x| ≤ 2*b/2^r

theorem ToneRoom.close (h : ToneRoom U Q r a b) :
    ∃ u v : ℕ → ℝ, CloseTables U Q r b u v := by
  let w := ripple Q r a b
  refine ⟨fun x => 1+w x,fun x => 1-w x,?_,?_,?_,?_⟩
  · intro x
    have hx : |w x| ≤ 1 := ripple_bound (by have := h.hq;omega) r a b x
    rw [Set.mem_Icc,Set.mem_Icc]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    constructor <;> constructor <;> linarith
  · have hx : (∑ p ∈ U, w p) = 0 := h.center
    simp [sum_add_distrib,sum_sub_distrib,hx]
  · have ht : (b:ℝ)/2 ≤ ∑ x ∈ U, |w x| := h.large
    simp only [show ∀ x, 1+w x-(1-w x) = 2*w x by intro x;ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),←mul_sum]
    linarith only [ht]
  · intro B hc
    have he : |∑ x ∈ U, w x * B.val x| ≤ (b:ℝ)*(1/2^r) := h.low B hc
    rw [←sum_sub_distrib]
    have h1 (x : ℕ) : (1+w x)*B.val x-(1-w x)*B.val x = 2*(w x*B.val x) := by ring
    simp only [h1,←mul_sum,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [←mul_div_assoc,mul_one] at he
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left he (by norm_num)

#print axioms ToneRoom.close

end ZwsAudit.PrimeMark
end
