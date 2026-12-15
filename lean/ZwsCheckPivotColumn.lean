import ZwsCheckPivotClean

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Pivot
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
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def ray (f : ℕ → ℝ) (a x : ℕ) := if a ∣ x then f x / x else 0

def columnAt (f : ℕ → ℝ) (Q a : ℕ) := ∑ d ∈ Icc 1 Q, ray f a d

lemma separate_clean (M a r : ℕ) :
    Zero.clean M (a*r) = Zero.clean M a * Zero.clean (M*a) r := by
  by_cases h : a.Coprime r
  · rw [Zero.clean_mul M h]
    have hh : r.Coprime a := Nat.Coprime.symm h
    have hx : Zero.clean M r = Zero.clean (M*a) r := by
      unfold Zero.clean
      by_cases t : r.Coprime M
      · rw [ite_eq_left t,ite_eq_left (Nat.coprime_mul_iff_right.mpr ⟨t,hh⟩)]
      have hu : ¬r.Coprime (M*a) := fun hc => t (Nat.coprime_mul_iff_right.mp hc).1
      rw [ite_eq_right t,ite_eq_right hu]
    rw [hx]
  have hs : ¬Squarefree (a*r) := fun t => h (Nat.coprime_of_squarefree_mul t)
  have hm : mob (a*r) = 0 := by
    rw [mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs];simp
  have hh : ¬r.Coprime a := fun t => h t.symm
  simp [Zero.clean,hm,Nat.coprime_mul_iff_right,hh]

lemma ray_eq (M Q : ℕ) (ha : 1 ≤ a) :
    columnAt (Zero.clean M) Q a =
      Zero.clean M a / (a:ℝ) * harmonicSum (Zero.clean (M*a)) (Q/a) := by
  have he := multiple_sum ha Q (fun x => Zero.clean M x / x)
  rw [multiples,sum_filter] at he
  rw [columnAt]
  simp only [ray]
  rw [he,harmonicSum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [separate_clean,Nat.cast_mul]
  ring

lemma ray_cost (M Q : ℕ) (ha : 1 ≤ a) :
    |columnAt (Zero.clean M) Q a| ≤ 2/(a:ℝ) := by
  rw [ray_eq M Q ha,abs_mul,abs_div,Nat.abs_cast]
  have ha1 := div_le_div_of_nonneg_right (clean_small M a) (Nat.cast_nonneg a)
  exact (mul_le_mul ha1 (mertens (M*a) (Q/a)) (abs_nonneg _) (by positivity)).trans_eq (by ring)

#print axioms separate_clean
#print axioms ray_eq
#print axioms ray_cost

end ZwsAudit.Pivot
end
