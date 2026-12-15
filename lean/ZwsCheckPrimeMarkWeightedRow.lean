import ZwsCheckPrimeMarkCubeDen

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

def softened (n r a b i v : ℕ) :=
  smoothCount n (1/4) (semis r a b) (upperPrimes n i) (zone n i v) (semiWeight r)

lemma soft_sieve (hg : GoodTheta C) (hc : 0 ≤ C) (hl : 1 ≤ log n) (ev : Even n)
    (hr : Nat.Prime r) (ha : 2 ≤ a) (hab : a ≤ b) (hb : r*b ≤ n)
    (hv : v ≤ i) (hz : 2 ≤ cut n v) (hs : cut n 6 < r) (hf : cut n 6 ≤ a)
    (hu : 14 ≤ v) :
    softened n r a b i v ≤
      2*((Ioc a b).card:ℝ) * faint n i v + (cut n 6:ℝ)*(2*C*apErr n) := by
  have hx := zsmall hu hz
  have ht : Disjoint (upperPrimes n i) (zone n i v) := disjoint_left.mpr
    fun _ h1 h2 => (mem_sdiff.mp h2).2 h1
  have hw : ∀ Q : Finset ℕ, upperPrimes n i ⊆ Q → Q ⊆ upperPrimes n i ∪ zone n i v →
      |sift n (semis r a b) Q (semiWeight r) -
        ((Ioc a b).card:ℝ)*Sieve.density (localMass n) Q| ≤
      ((Ioc a b).card:ℝ)*Sieve.density (localMass n) Q +
        (cut n 6:ℝ)*(2*C*apErr n) := by
    intro Q _ hQ
    have he : Q ⊆ upperPrimes n v := hQ.trans (union_subset (upper_sub n hv) sdiff_subset)
    have hlz := Real.log_pos (show (1:ℝ) < cut n v by exact_mod_cast hz)
    have hP : ∀ p ∈ Q, Nat.Prime p ∧ ltSum p ≤ log (cut n v) := by
      intro p hp
      obtain ⟨h1,h2⟩ := mem_upper.mp (he hp)
      exact ⟨h2,log_order h1⟩
    have hd := density_pos (P:=Q) ev (fun _ h => (hP _ h).1)
    have hh := sieve_fundamental (n:=n) (F:=semis r a b)
      (w:=semiWeight r) (y:=((Ioc a b).card:ℝ)) (ε:=2*C*apErr n)
      31 (budget31.trans (by norm_num)) hlz hP ev
      (fun _ _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _) (by unfold apErr; positivity)
      (fun q hq hh => by
        rw [sieve_level hz] at hh
        have hx' := (Nat.cast_le (α:=ℝ) |>.mp hh).trans hx
        exact semi_ap hg hc hl hr ha hab hb hq (hx'.trans_lt hs) (hx'.trans hf))
    rw [sieve_level hz] at hh
    refine hh.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hx) (by unfold apErr;positivity)))
    exact mul_le_of_le_one_left (by positivity) (by linarith only [budget31])
  have hw' := smooth_bound (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) ht hw
  unfold softened faint
  linarith only [(abs_le.mp hw').2]

#print axioms soft_sieve

end ZwsAudit.PrimeMark
end
