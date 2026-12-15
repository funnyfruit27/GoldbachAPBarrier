import ZwsCheckPrimeMarkToneShift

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

def toneSmooth (K : ℕ) (f : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => f
  | r+1 => toneAvg K (toneSmooth K f r)

variable {f : ℕ → ℂ} {z : ℂ}

theorem Twisted.drop (hd : 0 < d) (ht : d ≤ Q)
    (h : Twisted d (slowRoot Q ^ d) f) (hf : ∀ x, ‖f x‖ ≤ C) (x : ℕ) :
    ‖toneAvg (4*Q) f x‖ ≤ C/2 := by
  have hq := hd.trans_le ht
  have h1 := (mul_le_mul_of_nonneg_right (slow_gap hd ht)
    (norm_nonneg (toneBlock (4*Q) f x))).trans (h.bill hf (4*Q) x)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ)<Q)] at h1
  rw [toneAvg,norm_div,Complex.norm_natCast,Nat.cast_mul,Nat.cast_ofNat,
    div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<d)
  linarith only [h1]

theorem Twisted.iterate (hd : 0 < d) (ht : d ≤ Q)
    (h : Twisted d (slowRoot Q ^ d) f) (hf : ∀ x, ‖f x‖ ≤ C) (r : ℕ) :
    Twisted d (slowRoot Q ^ d) (toneSmooth (4*Q) f r) ∧
    ∀ x, ‖toneSmooth (4*Q) f r x‖ ≤ C/2^r := by
  induction r with
  | zero => simpa only [toneSmooth,pow_zero,div_one] using And.intro h hf
  | succ r ih =>
    refine ⟨ih.1.avg _,fun x => ?_⟩
    rw [toneSmooth,pow_succ,←div_div]
    exact Twisted.drop hd ht ih.1 ih.2 x

def toneRead (Q : ℕ) (f : ℕ → ℝ) (x : ℕ) := slowRoot Q ^ x * (f x:ℂ)

theorem grid_smooth (b : GridRead Q) (hc : ∀ a, |b.test a| ≤ C) (r x : ℕ) :
    ‖toneSmooth (4*Q) (toneRead Q b.val) r x‖ ≤ C/2^r := by
  have h : Twisted b.d (slowRoot Q ^ b.d) (toneRead Q b.val) := by
    intro a
    have he : b.val (a+b.d) = b.val a := by
      rw [GridRead.val,GridRead.val,Nat.cast_add,ZMod.natCast_self,add_zero]
    rw [toneRead,he,toneRead,pow_add,mul_comm (slowRoot Q ^ a),mul_assoc]
  refine (Twisted.iterate b.hd b.hq h (C:=C) ?_ r).2 x
  intro a
  rw [toneRead,norm_mul,norm_pow,slow_norm,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact hc _

#print axioms Twisted.drop
#print axioms Twisted.iterate
#print axioms grid_smooth

end ZwsAudit.PrimeMark
end
