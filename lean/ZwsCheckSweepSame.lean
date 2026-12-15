import ZwsCheckSweepCount

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

lemma agree (hD : D ≤ Q)
    (h : ∀ d ∈ p.divisors, d ≤ Q → d ≤ D) : plain D p = plain Q p := by
  refine sum_congr rfl fun d hd => ?_
  have hh : d ≤ D ↔ d ≤ Q := ⟨fun t => t.trans hD,h _ hd⟩
  simp only [hh]

lemma reversal_witness (hn : 4096 ≤ n) (hB : 1 ≤ cut n k)
    (hR : 1 ≤ cut n j) (hD : rangeAt n k D) (hp : p ∈ reversedAt n i j D false) :
    (∃ d ∈ p.divisors, D < d ∧ d * cut n j ≤ standard n) ∧
    ((plain (standard n) p < 0 ∧ 0 < plain D p ∧ jumps (standard n) (cut n j) p) ∨
     (0 < plain (standard n) p ∧ plain D p < 0 ∧ jumps D 1 p)) := by
  obtain ⟨hv,hw⟩ := mem_filter.mp hp
  obtain ⟨ha,hg⟩ := mem_filter.mp hv
  have hs := (mem_filter.mp ha).2.1
  have hx := (both_here ha).1
  have hh := floorLoss_pos i
  have ht : plain (standard n) p * plain D p < 0 :=
    hw.trans_le (neg_nonpos.mpr (mul_nonneg hh.le (sq_nonneg _)))
  have hu := (fits_high hB (in_range hD false)).1
  constructor
  · by_contra! h
    have he : plain D p = plain (standard n) p := by
      apply agree hu
      intro d hd hq
      exact le_of_not_gt fun h1 =>
        (h _ hd h1).not_ge (hg d hd (hq.trans (Nat.le_mul_of_pos_right _ hR)))
    rw [he,← sq] at ht
    exact ht.not_ge (sq_nonneg _)
  rcases mul_neg_iff.mp ht with hh|hh
  · have hy : separated D 1 p := by
      intro d _ hd
      simpa using hd
    exact Or.inr ⟨hh.1,hh.2,crossing hD.1 le_rfl hx hs hy hh.2⟩
  exact Or.inl ⟨hh.1,hh.2,crossing (standard_upper hn).2 hR hx hs hg hh.1⟩

#print axioms reversal_witness

end ZwsAudit.Sweep
end
