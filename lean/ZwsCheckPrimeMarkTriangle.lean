import ZwsCheckPrimeMarkSigns
import ZwsCheckPrimeMarkGap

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

def markId (Y D d : ℕ) := freeOfLarge Y d ∧ d ≤ D

lemma transposed_mark (Y D d : ℕ) :
    part Y d * (if d ≤ D then 1 else 0) =
      if markId Y D d then mob d else 0 := by
  unfold markId part
  split_ifs <;> simp_all

namespace Triad
variable (htd : Triad Q p r s t)
include htd

theorem weight_read (hY : 1 ≤ Y) (hD : Y ≤ D) (hv : D ≤ Q) :
    multi Y D p =
      1 + (if r ≤ Y then -1 else 0) + (if s ≤ Y then -1 else 0) +
        (if t ≤ Y then -1 else 0) +
        (if s ≤ Y ∧ r*s ≤ D then 1 else 0) +
        (if t ≤ Y ∧ r*t ≤ D then 1 else 0) +
        (if t ≤ Y ∧ s*t ≤ D then 1 else 0) +
        (if t ≤ Y ∧ r*s*t ≤ D then -1 else 0) := by
  have hrs := (Nat.coprime_primes htd.first htd.second).mpr htd.lt.ne
  have hst := (Nat.coprime_primes htd.second htd.third).mpr htd.gt.ne
  have hrt := (Nat.coprime_primes htd.first htd.third).mpr (htd.lt.trans htd.gt).ne
  have hr := htd.lt
  have hs := htd.gt
  have h1 : markId Y D 1 := ⟨fun _ hp hd => (hp.not_dvd_one hd).elim,hY.trans hD⟩
  have a1 : markId Y D r ↔ r ≤ Y := by rw [markId,free_prime htd.first]; omega
  have a2 : markId Y D s ↔ s ≤ Y := by rw [markId,free_prime htd.second]; omega
  have a3 : markId Y D t ↔ t ≤ Y := by rw [markId,free_prime htd.third]; omega
  have a4 : markId Y D (r*s) ↔ s ≤ Y ∧ r*s ≤ D := by
    rw [markId,free_mul,free_prime htd.first,free_prime htd.second];omega
  have a5 : markId Y D (r*t) ↔ t ≤ Y ∧ r*t ≤ D := by
    rw [markId,free_mul,free_prime htd.first,free_prime htd.third];omega
  have a6 : markId Y D (s*t) ↔ t ≤ Y ∧ s*t ≤ D := by
    rw [markId,free_mul,free_prime htd.second,free_prime htd.third];omega
  have a7 : markId Y D (r*s*t) ↔ t ≤ Y ∧ r*s*t ≤ D := by
    rw [markId,free_mul,free_mul,free_prime htd.first,free_prime htd.second,
      free_prime htd.third];omega
  unfold multi
  rw [htd.eight _ (by
    intro d _ hd
    by_contra! hh
    exact hd (by rw [ite_eq_right (hv.trans_lt hh).not_ge,mul_zero]))]
  simp only [transposed_mark,ite_eq_left h1,a1,a2,a3,a4,a5,a6,a7,
    show mob 1 = 1 by simp [mob],
    Zero.mob_mul (Nat.coprime_mul_iff_left.mpr ⟨hrt,hst⟩),Zero.mob_mul hrs,
    Zero.mob_mul hst,Zero.mob_mul hrt,Zero.mobp htd.first,Zero.mobp htd.second,
    Zero.mobp htd.third,neg_mul,neg_neg,one_mul]

end Triad

#print axioms transposed_mark
#print axioms Triad.weight_read

end ZwsAudit.PrimeMark
end
