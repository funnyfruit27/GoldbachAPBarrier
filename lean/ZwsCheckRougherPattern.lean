import ZwsCheckRougherColors

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma stencil_apply (hm : 1 ≤ m) (u : ℕ → ℝ) (Q : ℕ) :
    stencil Q u m = ∑ d ∈ m.divisors, if d ≤ Q then u d else 0 := by
  have he : (Icc 1 Q).filter (fun e => e ∣ m) = m.divisors.filter (fun d => d ≤ Q) := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2,by omega⟩,h.1.2⟩,fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm,h.2⟩,h.1.1⟩⟩
  simp only [stencil,divides,mul_ite,mul_one,mul_zero,← sum_filter,he]

def heavy (M Q d : ℕ) : ℝ := if Q < d^2 ∧ d ∣ M then tau d ^ 2 else 0
lemma heavy_nn (M Q d : ℕ) : 0 ≤ heavy M Q d := by unfold heavy;split <;> positivity

variable {f : ℕ → ℝ}

def entry (M Q : ℕ) (f : ℕ → ℝ) (d : ℕ) :=
  if Q < d^2 ∧ d ∣ M then Tune.raw d f else 0

lemma pattern_exact (hm : 1 ≤ m) (M Q : ℕ) (f : ℕ → ℝ) :
    f (m.gcd M) - stencil Q (mask M Q f) m = tally (entry M Q f) m := by
  rw [reconstruct f hm,stencil_apply hm,← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hp : d ≤ d^2 := by have := Nat.pos_of_mem_divisors hd;nlinarith
  by_cases h : d ∣ M
  · by_cases he : d^2 ≤ Q
    · simp [mask,entry,h,he,hp.trans he,not_lt.mpr he]
    simp [mask,entry,h,he,lt_of_not_ge he]
  simp [mask,entry,h]

lemma Colors.square (hf : Colors f) (hm : 1 ≤ m) (M Q : ℕ) :
    (f (m.gcd M) - stencil Q (mask M Q f) m) ^ 2 ≤ tally (heavy M Q) m * tau m := by
  rw [pattern_exact hm,tally]
  have hh := sum_mul_sq_le_sq_mul_sq m.divisors (entry M Q f) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right (sum_le_sum fun d _ => ?_) (by positivity))
  unfold entry heavy
  split
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf.raw_size _) _
  simp

#print axioms pattern_exact
#print axioms Colors.square

end ZwsAudit.Rougher
end
