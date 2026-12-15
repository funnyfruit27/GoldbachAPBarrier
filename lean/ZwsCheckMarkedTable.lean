import ZwsCheckMarkedTail

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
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
open ZwsAudit.Rougher
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def table (Q M K : ℕ) (f : ℕ → ℕ → ℝ) (e d : ℕ) :=
  mask K Q (fun b => mask M Q (fun a => f a b) e) d

def admissible (f : ℕ → ℕ → ℝ) : Prop := f 1 1 = 1 ∧ ∀ a b, |f a b| ≤ 1

variable {f : ℕ → ℕ → ℝ}

lemma admissible.row (hf : admissible f) (M Q e b : ℕ) :
    |mask M Q (fun a => f a b) e| ≤ tau e := by
  simpa only [one_mul] using mask_size (f:=fun a => f a b) (fun a => hf.2 a b) M Q e

lemma admissible.norm (hf : admissible f) (Q M K e d : ℕ) :
    |table Q M K f e d| ≤ tau e * tau d := mask_size (hf.row M Q e) _ _ _

lemma admissible.one (hf : admissible f) (hq : 1 ≤ Q) (M K : ℕ) :
    table Q M K f 1 1 = 1 := by
  simp [table,mask,hq,Tune.raw,hf.1]

lemma table_vanish (M K : ℕ) (h : ¬(e ≤ Nat.sqrt Q ∧ d ≤ Nat.sqrt Q)) :
    table Q M K f e d = 0 := by
  by_cases hd : d ≤ Nat.sqrt Q
  · have he : ¬ e^2 ≤ Q := fun v => h ⟨Nat.le_sqrt.mpr (by rwa [← sq]),hd⟩
    simp [table,mask,he,Tune.raw]
  have hh : ¬ d^2 ≤ Q := fun v => hd (Nat.le_sqrt.mpr (by rwa [← sq]))
  simp [table,mask,hh]

def matrixValue (Q M K : ℕ) (f : ℕ → ℕ → ℝ) (p m : ℕ) :=
  stencil Q (fun e => stencil Q (table Q M K f e) m) p

lemma sum_dvd_price (p : ℕ) : ∑ e ∈ p.divisors, tau e ≤ tau p ^ 2 := by
  rw [sq]
  calc
    _ ≤ ∑ _ ∈ p.divisors, tau p := by
      refine sum_le_sum fun e he => Nat.cast_le.mpr (card_le_card ?_)
      exact fun d hd => Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hd)
        (Nat.dvd_of_mem_divisors he),(Nat.mem_divisors.mp he).2⟩
    _ = _ := by rw [sum_const,nsmul_eq_mul];rfl

#print axioms admissible.norm
#print axioms table_vanish
#print axioms sum_dvd_price

end ZwsAudit.Marked
end
