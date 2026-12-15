import ZwsCheckSweepWord

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

lemma probe_one (n : ℕ) (hp : 0 < p) : probe n 1 p = 1 := by
  have hu := Nat.mem_divisors.mpr ⟨one_dvd p,hp.ne'⟩
  rw [probe,sum_eq_single_of_mem 1 hu]
  · simp
  intro d hd h1
  have h2 := Nat.pos_of_mem_divisors hd
  rw [ite_eq_right (by omega : ¬ d ≤ 1),mul_zero]

lemma probe_box (hp : p ∈ kept n i j a b) (hD : 1 ≤ D) (hE : 1 ≤ E) :
    probe n D p * probe n E (n-p) =
    1 + testAt (box (cut n i) D E) (weightAt n) n p := by
  let z := cut n i
  obtain ⟨hm,hs,ht⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hx := (mem_filter.mp (mem_filter.mp hm).1).2
  have hv : (1,1) ∈ words z D ×ˢ words z E :=
    mem_product.mpr ⟨words_one _ hD,words_one _ hE⟩
  let f := fun v => weightAt n v * flag n p v
  have hg : f (1,1) = 1 := by simp [f,weightAt,flag,divides]
  have he := add_sum_erase (words z D ×ˢ words z E) f hv
  rw [hg] at he
  refine Eq.trans ?_ he.symm
  rw [probe_eq hs hx.2.2.1,probe_eq ht hx.2.2.2,Finset.sum_product,sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by unfold f flag weightAt;dsimp;ring

def paired (n i j a b D E : ℕ) := ∑ p ∈ kept n i j a b,
  probe n D p * probe n E (n-p) * modelValue n p

lemma difference (n i j a b : ℕ) (hD : 1 ≤ D) (hE : 1 ≤ E) :
    paired n i j a b D E - tally n i j a b =
    testSum (box (cut n i) D E) (weightAt n) n (kept n i j a b) (modelValue n) := by
  rw [paired,tally,testSum,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [probe_box hp hD hE]
  ring

#print axioms probe_box
#print axioms difference

end ZwsAudit.Sweep
end
