import ZwsCheckPrimeMarkCash

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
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

def freeOfLarge (Y d : ℕ) := ∀ r : ℕ, r.Prime → r ∣ d → r ≤ Y
def part (Y d : ℕ) := if freeOfLarge Y d then mob d else 0
def squareWeight (Y : ℕ) (v : ℕ × ℕ) := part Y v.1 * part Y v.2

lemma part_one (Y : ℕ) : part Y 1 = 1 := by
  have he : freeOfLarge Y 1 := fun _ hp hd => (hp.not_dvd_one hd).elim
  simp [part,he,mob]

lemma part_le (Y q : ℕ) : |part Y q| ≤ 1 := by
  unfold part
  split
  · exact Zero.mob_le _
  norm_num

lemma square_disk (Y z D E : ℕ) : disk (Sweep.box z D E) (squareWeight Y) := by
  intro v _
  rw [squareWeight,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (part_le _ _)).trans (part_le _ _)

def multi (n D p : ℕ) := ∑ d ∈ p.divisors, part n d * (if d ≤ D then 1 else 0)

lemma multi_eq (hs : Squarefree p) (hp : beyond z p) (n D : ℕ) :
    multi n D p = ∑ d ∈ words z D, part n d * divides d p := by
  simp only [multi,divides,mul_ite,mul_one,mul_zero,← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext d
  rw [mem_filter,mem_filter,words,mem_filter,mem_Icc]
  constructor
  · rintro ⟨h1,h2⟩
    have hu := Nat.dvd_of_mem_divisors h1
    exact ⟨⟨⟨Nat.pos_of_mem_divisors h1,h2⟩,hs.squarefree_of_dvd hu,
      fun r hr hh => hp r hr (dvd_trans hh hu)⟩,hu⟩
  rintro ⟨⟨⟨_,h1⟩,_⟩,h2⟩
  exact ⟨Nat.mem_divisors.mpr ⟨h2,hs.ne_zero⟩,h1⟩

lemma multi_box (Y : ℕ) (hp : p ∈ kept n i j a b) (hD : 1 ≤ D) (hE : 1 ≤ E) :
    multi Y D p * multi Y E (n-p) =
    1 + testAt (Sweep.box (cut n i) D E) (squareWeight Y) n p := by
  let z := cut n i
  obtain ⟨hm,hs,ht⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hx := (mem_filter.mp (mem_filter.mp hm).1).2
  have hv : (1,1) ∈ words z D ×ˢ words z E :=
    mem_product.mpr ⟨words_one _ hD,words_one _ hE⟩
  let f := fun v => squareWeight Y v * Sweep.flag n p v
  have hg : f (1,1) = 1 := by simp [f,squareWeight,part_one,Sweep.flag,divides]
  have he := add_sum_erase (words z D ×ˢ words z E) f hv
  rw [hg] at he
  refine Eq.trans ?_ he.symm
  rw [multi_eq hs hx.2.2.1,multi_eq ht hx.2.2.2,Finset.sum_product,sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by unfold f Sweep.flag squareWeight;dsimp;ring

def multiSum (n i j a b Y D E : ℕ) := ∑ p ∈ kept n i j a b,
  multi Y D p * multi Y E (n-p) * modelValue n p

lemma multi_difference (n i j a b : ℕ) (hD : 1 ≤ D) (hE : 1 ≤ E) :
    multiSum n i j a b Y D E - tally n i j a b =
    testSum (Sweep.box (cut n i) D E) (squareWeight Y) n (kept n i j a b) (modelValue n) := by
  rw [multiSum,tally,testSum,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [multi_box Y hp hD hE]
  ring

#print axioms part_one
#print axioms part_le
#print axioms square_disk
#print axioms multi_eq
#print axioms multi_box
#print axioms multi_difference

end ZwsAudit.PrimeMark
end
