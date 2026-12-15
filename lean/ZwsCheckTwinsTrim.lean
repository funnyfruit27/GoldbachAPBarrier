import ZwsCheckTwinsCore

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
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
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def clipped (n i a b : ℕ) := (arena n a b).filter (fun p => both n (cut n i) p)
def modest (n i a b : ℕ) := (clipped n i a b).filter (fun p => peak n p ≤ depthAt i)
def refined (n i a b : ℕ) := (modest n i a b).filter (fun p => Squarefree p ∧ Squarefree (n-p))

def total (n : ℕ) (U : Finset ℕ) := ∑ p ∈ U, baseValue n (standard n) p

theorem as_total (hw : Piece n a b) (i : ℕ) :
    roughCell n (cut n i) a b = total n (clipped n i a b) := by
  rw [roughCell,total,clipped,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨ha,hb⟩ := mem_Ioo.mp (contained_all hw hp)
  split
  · rename_i h
    rw [pass_present h,mul_one]
  rename_i h
  rw [pass_absent ha hb h,mul_zero]

lemma shave (h : V ⊆ U) (n : ℕ) :
    |total n U - total n V| ≤ ∑ p ∈ U \ V, |baseValue n (standard n) p| := by
  rw [total,total,← sum_sdiff_eq_sub h]
  exact abs_sum_le_sum_abs ..

lemma peak_control (hn : 4096 ≤ n) (hl : 1 ≤ log n) (ev : Even n)
    (hc : Controlled C) (hi : 5 ≤ i) (hz : 4 ≤ cut n i) (a b : ℕ) :
    |total n (clipped n i a b) - total n (modest n i a b)| ≤
      C * capacityAt n / (2:ℝ)^(i+1) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  let U := clipped n (i+1) a b \ modest n (i+1) a b
  have hh (p) (hp : p ∈ U) := (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have ht (p) (hp : p ∈ U) : depthAt i ≤ peak n p := by
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hp
    have hr : ¬ peak n p ≤ depthAt (i+1) := fun h => hb (mem_filter.mpr ⟨ha,h⟩)
    unfold depthAt at *
    omega
  have he := hc hn hl ev (by omega : 4 ≤ i) hz U hh ht
  refine (shave (show modest n (i+1) a b ⊆ clipped n (i+1) a b from filter_subset ..) n).trans ?_
  refine le_trans ?_ he
  refine sum_le_sum fun p _ => ?_
  rw [largeFee,mul_assoc]
  exact le_mul_of_one_le_right (abs_nonneg _)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))

#print axioms as_total
#print axioms peak_control

end ZwsAudit.Twins
end
