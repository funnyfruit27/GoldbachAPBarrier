import ZwsCheckPrimeMarkToneCircle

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

def toneBlock (K : ℕ) (f : ℕ → ℂ) (x : ℕ) := ∑ i ∈ range K, f (x+i)
def toneAvg (K : ℕ) (f : ℕ → ℂ) (x : ℕ) := toneBlock K f x / (K:ℂ)
def Twisted (d : ℕ) (z : ℂ) (f : ℕ → ℂ) := ∀ x, f (x+d) = z * f x

variable {f : ℕ → ℂ} {z : ℂ}

lemma tone_bound (hf : ∀ x, ‖f x‖ ≤ C) (K x : ℕ) :
    ‖toneBlock K f x‖ ≤ (K:ℝ)*C := by
  simpa only [toneBlock,sum_const,card_range,nsmul_eq_mul] using
    (norm_sum_le_of_le (range K) (f:=fun i => f (x+i)) (n:=fun _ => C) (fun i _ => hf (x+i)))

lemma tone_join (K d x : ℕ) (f : ℕ → ℂ) :
    toneBlock (K+d) f x = toneBlock K f x + toneBlock d f (x+K) := by
  simp only [toneBlock,sum_range_add,Nat.add_assoc]

lemma Twisted.block (ht : Twisted d z f) (K x : ℕ) :
    toneBlock K f (x+d) = z * toneBlock K f x := by
  unfold toneBlock
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.add_right_comm,ht (x+i)]

lemma Twisted.avg (ht : Twisted d z f) (K : ℕ) : Twisted d z (toneAvg K f) := by
  intro x
  rw [toneAvg,ht.block,toneAvg,mul_div_assoc]

lemma Twisted.delta (ht : Twisted d z f) (K x : ℕ) :
    (z-1)*toneBlock K f x = toneBlock d f (x+K) - toneBlock d f x := by
  have h := tone_join d K x f
  rw [Nat.add_comm d K,tone_join,ht.block] at h
  linear_combination -h

lemma Twisted.bill (ht : Twisted d z f) (hf : ∀ x, ‖f x‖ ≤ C) (K x : ℕ) :
    ‖z-1‖ * ‖toneBlock K f x‖ ≤ 2*(d:ℝ)*C := by
  rw [← norm_mul,ht.delta]
  apply (norm_sub_le _ _).trans
  linarith only [tone_bound hf d (x+K),tone_bound hf d x]

#print axioms tone_bound
#print axioms tone_join
#print axioms Twisted.block
#print axioms Twisted.avg
#print axioms Twisted.delta
#print axioms Twisted.bill

end ZwsAudit.PrimeMark
end
