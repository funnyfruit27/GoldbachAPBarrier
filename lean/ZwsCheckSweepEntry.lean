import ZwsCheckSweepTest

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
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
open ZwsAudit.Twins
open ZwsAudit.Strip
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

lemma entry_bound (h : Edges n a b Q L T)
    (he : 1 ≤ e) (hd : 1 ≤ d) (hx : 1 < e*d) (hu : e*d ≤ Q) :
    |bothAt n a b Q e d| ≤ L+T := by
  rcases he.eq_or_lt with rfl|he
  · rw [one_mul] at hx hu
    exact (h.right d (mem_Icc.mpr ⟨hx,hu⟩)).trans (le_add_of_nonneg_right h.nonneg)
  rcases hd.eq_or_lt with rfl|hd
  · rw [mul_one] at hu
    exact (h.left e (mem_Icc.mpr ⟨he,hu⟩)).trans (le_add_of_nonneg_right h.nonneg)
  exact (h.interior e d he hd hu).trans (le_add_of_nonneg_left h.nn)

def atomAt (n a b Q : ℕ) (v : ℕ × ℕ) (S T : Finset ℕ) :=
  Twins.parity S * Twins.parity T *
    bothAt n a b Q (v.1.lcm (modulus S)) (v.2.lcm (modulus T))

lemma atom_price (h : Edges n a b (standard n) L T) (hf : Allowed n i k F)
    (hv : v ∈ F) (hu : modulus U ∈ Icc 1 (cut n k))
    (hw : modulus W ∈ Icc 1 (cut n k)) :
    |atomAt n a b (standard n) v U W| ≤ L+T := by
  obtain ⟨h1,h2,_,_,h3⟩ := hf.valid v hv
  obtain ⟨ha,hb⟩ := mem_Icc.mp hu
  obtain ⟨hc,hd⟩ := mem_Icc.mp hw
  have hp := Nat.pos_of_ne_zero h1.ne_zero
  have ht := Nat.pos_of_ne_zero h2.ne_zero
  have he := Nat.lcm_pos hp ha
  have hg := Nat.lcm_pos ht hc
  simp only [atomAt,Twins.parity,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  refine entry_bound h he hg (h3.trans_le (Nat.mul_le_mul
    (Nat.le_of_dvd he (Nat.dvd_lcm_left ..)) (Nat.le_of_dvd hg (Nat.dvd_lcm_left ..)))) ?_
  have hh := Nat.mul_le_mul (Nat.le_of_dvd (Nat.mul_pos hp ha) (Nat.lcm_dvd_mul _ _))
    (Nat.le_of_dvd (Nat.mul_pos ht hc) (Nat.lcm_dvd_mul _ _))
  refine hh.trans (le_trans ?_ (hf.maxprod v hv))
  rw [mul_mul_mul_comm]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul hb hd).trans
    (by rw [← sq];exact Nat.pow_le_pow_right (ha.trans hb) (by decide)))

#print axioms entry_bound
#print axioms atom_price

end ZwsAudit.Sweep
end
