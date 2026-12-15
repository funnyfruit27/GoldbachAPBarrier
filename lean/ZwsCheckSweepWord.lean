import ZwsCheckSweepBox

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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

def chip (n d : ℕ) := mob d * (1-log d / log n)

@[simp] lemma chip_one (n : ℕ) : chip n 1 = 1 := by simp [chip]

lemma chip_abs (hl : 0 < log n) (hd : d ≤ n) : |chip n d| ≤ 1 := by
  have h1 := div_nonneg (log_nn d) hl.le
  have h2 := (div_le_one hl).mpr (log_order hd)
  have hh : |1-log d / log n| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [chip,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le d)).trans hh

def weightAt (n : ℕ) (v : ℕ × ℕ) := chip n v.1 * chip n v.2

lemma test_ok (hl : 0 < log n) (hD : D ≤ n) (hE : E ≤ n) (z : ℕ) :
    disk (box z D E) (weightAt n) := by
  intro v hv
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_erase.mp hv).2
  have h1 := (mem_Icc.mp (mem_filter.mp ha).1).2.trans hD
  have h2 := (mem_Icc.mp (mem_filter.mp hb).1).2.trans hE
  rw [weightAt,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (chip_abs hl h2)).trans (chip_abs hl h1)

def probe (n D p : ℕ) := ∑ d ∈ p.divisors, chip n d * (if d ≤ D then 1 else 0)

lemma probe_eq (hs : Squarefree p) (hp : beyond z p) (n D : ℕ) :
    probe n D p = ∑ d ∈ words z D, chip n d * divides d p := by
  simp only [probe,divides,mul_ite,mul_one,mul_zero,← sum_filter]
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

#print axioms chip_abs
#print axioms probe_eq

end ZwsAudit.Sweep
end
