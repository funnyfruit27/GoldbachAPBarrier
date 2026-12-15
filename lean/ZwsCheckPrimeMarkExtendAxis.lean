import ZwsCheckPrimeMarkExtendRaw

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

def axisPrice (n : ℕ) (C : ℝ) := C * apErr n * (2 * log n)
def fullPrice (n Q K r q : ℕ) (C : ℝ) :=
  rawPrice n Q K r q + if r=1 then axisPrice n C else 0

lemma axis_nn (n : ℕ) (hc : 0 ≤ C) : 0 ≤ axisPrice n C := by
  have := log_nn n
  unfold axisPrice apErr
  positivity

lemma axis_eq (h : Ready n Q C T) (hw : Piece n a b) (hd : 1 < d) (hh : d ≤ start n) :
    bothAt n a b Q 1 d =
      ∑ p ∈ Ioc a b, divides d (n-p) * Tune.rest Q p * log (n-p:ℕ) := by
  rw [bothAt,arena,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  rw [rest_formula h.startQ (h.both_large hw hp).1]
  by_cases hv : d ∣ n-p
  · have h1 := short_factor hw hp hd hh hv
    by_cases he : p.Prime <;> simp [h1,he,divides,baseValue]
  simp [divides,hv]

lemma axis_long (h : Ready n Q C T) (hw : Piece n a b) (hs : Span Q K r q 1 d)
    (hh : q*K ≤ start n) :
    |bothAt n a b Q 1 d| ≤ rawPrice n Q K r q + axisPrice n C := by
  have hf := hw.frame h.big h.high
  have hd := hs.limits.2.2.trans hh
  rw [axis_eq h hw hs.limits.2.1 hd]
  have ht := counted_profile h hf hs le_rfl (Nat.ModEq.refl n)
  have hx : Nat.lcm 1 d = d := Nat.dvd_antisymm (Nat.lcm_dvd (one_dvd _) dvd_rfl)
    (Nat.dvd_lcm_right ..)
  rw [hx] at ht
  have h4 : stable a b (fun p => divides d (n-p) * ZwsAudit.theta p - localMass n d)
      (C * apErr n) := by
    intro j ha hb
    simp only [prime_exact,first_rows ha]
    exact h.ap.2 hf j ha hb d hs.right.1 (hd.trans hw.left)
  have hu := ht.sub h4
  simp only [sub_sub_sub_cancel_right,← mul_sub] at hu
  have h0 : 0 ≤ toll n * adjusted n Q K r q + C * apErr n := by
    have := adjusted_nn n Q K r q
    have := h.ap.1
    have := log_nn n
    have := env_nn n
    unfold toll apErr
    positivity
  rw [rawPrice,axisPrice,← add_mul]
  exact descending n b h0 hu b hw.sorted le_rfl

theorem large_bound (h : Ready n Q C T) (hw : Piece n a b) (hs : Span Q K r q e d)
    (hh : q*K ≤ start n) : |bothAt n a b Q e d| ≤ fullPrice n Q K r q C := by
  rw [fullPrice]
  rcases hs.left.1.eq_or_lt with he|he
  · subst e
    rw [ite_eq_left (Nat.eq_one_of_dvd_one hs.left.2.1)]
    exact axis_long h hw hs hh
  exact (both_joint_large h hw hs hh he).trans
    (le_add_of_nonneg_right (by split; exact axis_nn _ h.ap.1.le; exact le_rfl))

#print axioms axis_nn
#print axioms axis_eq
#print axioms axis_long
#print axioms large_bound

end ZwsAudit.PrimeMark
end
