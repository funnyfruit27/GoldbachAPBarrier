import ZwsCheckPrimeMarkTonePulse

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

/-- Smooth a length-b interval by r independent nonnegative shifts smaller than K. -/
def softWindow (K b : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, a, p => if p ∈ Ico a (a+b) then 1 else 0
  | r+1, a, p => (∑ i ∈ range K, softWindow K b r (a+i) p) / K

lemma soft_bounds (hk : 0 < K) (b r a p : ℕ) :
    softWindow K b r a p ∈ Set.Icc (0:ℝ) 1 := by
  induction r generalizing a with
  | zero =>
    rw [softWindow]
    split <;> simp
  | succ r ih =>
    rw [softWindow]
    constructor
    · exact div_nonneg (sum_nonneg fun i _ => (ih (a+i)).1) (Nat.cast_nonneg _)
    rw [div_le_iff₀ (by positivity : (0:ℝ) < K)]
    simpa using sum_le_sum (s:=range K) (fun i _ => (ih (a+i)).2)

lemma soft_sum (hs : Ico a (a+b+r*K) ⊆ U) (f : ℕ → ℂ) :
    (∑ p ∈ U, (softWindow K b r a p:ℂ)*f p) =
      ∑ t ∈ range b, toneSmooth K f r (a+t) := by
  induction r generalizing a with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at hs
    rw [←sum_subset hs (f:=fun p => (softWindow K b 0 a p:ℂ)*f p) ?_]
    · refine Eq.trans (sum_congr rfl (g:=f) ?_) ?_
      · intro p hp
        simp [softWindow,hp]
      rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
      rfl
    intro p _ hp
    simp [softWindow,hp]
  | succ r ih =>
    have ht (i) (hi : i ∈ range K) : Ico (a+i) (a+i+b+r*K) ⊆ U := by
      apply Subset.trans _ hs
      intro p hp
      rw [mem_Ico] at hp ⊢
      rw [mem_range] at hi
      rw [Nat.succ_mul]
      omega
    simp only [softWindow,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,
      div_mul_eq_mul_div,sum_mul,←sum_div]
    rw [sum_comm]
    have he := sum_congr (s₁:=range K) rfl (fun i hi => ih (ht i hi))
    rw [he,sum_comm]
    simp only [toneSmooth,toneAvg,toneBlock,←sum_div]
    exact congrArg (· / (K:ℂ)) (sum_congr rfl fun t _ => sum_congr rfl fun i _ => by rw [Nat.add_right_comm a i t])

#print axioms soft_bounds
#print axioms soft_sum

end ZwsAudit.PrimeMark
end
