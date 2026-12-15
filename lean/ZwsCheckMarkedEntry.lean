import ZwsCheckMarkedPower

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

def apPiece (n e X p : ℕ) :=
  (divides e (n-p) * ZwsAudit.theta p) * factor X (n-p) - attached n e X

lemma ap_identity (n e X p : ℕ) :
    apPiece n e X p = block X (fun d => Quint.residual n (e.lcm d) p) := by
  rw [apPiece,factor,attached,block_scale,block_sub]
  apply congrArg (block X)
  funext d
  rw [← prime_exact]
  unfold divides
  simp only [Nat.lcm_dvd_iff]
  split_ifs <;> simp_all

lemma ap_charge (hw : Frame n a b) (hc : 0 ≤ C) (hr : GoodRows n a b C)
    (he : 1 ≤ e) (hx : X ≤ n) (hu : e*X ≤ a) :
    stable a b (apPiece n e X) (X * envelope n ^ 2 * C) := by
  intro j ha hb
  simp_rw [ap_identity]
  rw [block_swap X (Ioc a j) (fun p d => Quint.residual n (e.lcm d) p)]
  refine block_bound (by have := hw.large;omega) hx hc fun d hd => ?_
  rw [first_rows ha]
  have hp := (mem_Icc.mp hd).1
  have hs : e.lcm d ≤ a := (Nat.le_of_dvd (Nat.mul_pos he hp)
    (Nat.lcm_dvd_mul e d)).trans ((Nat.mul_le_mul_left e (mem_Icc.mp hd).2).trans hu)
  exact hr j ha hb _ (Nat.lcm_pos he hp) hs

def APfee (n a b Q : ℕ) (C Z : ℝ) :=
  ((8*Q:ℕ):ℝ) * envelope n ^ 2 * (C * apErr n) + Tune.length a b * Z

def costs (n e Q : ℕ) (Z : ℝ) : Prop :=
  0 ≤ Z ∧ ∀ X, Q ≤ X → X ≤ 8*Q → |attached n e X| ≤ Z

lemma ap_centered (h : Ready n Q C T) (hw : Frame n a b) (he : 1 ≤ e)
    (hu : e * (8*Q) ≤ a) (hc : costs n e Q Z) (hx : Q ≤ X) (hy : X ≤ 8*Q) :
    stable a b (fun p => divides e (n-p) * ZwsAudit.theta p * factor X (n-p) - 0)
      (APfee n a b Q C Z) := by
  have hh : 0 ≤ C * apErr n := by have := h.ap.1; unfold apErr;positivity
  have ht : stable a b (fun p => divides e (n-p) * ZwsAudit.theta p * factor X (n-p)
      - attached n e X) (X * envelope n ^ 2 * (C * apErr n)) :=
    ap_charge hw hh (h.ap.2 hw) he (hy.trans h.limit) ((Nat.mul_le_mul_left _ hy).trans hu)
  have hv : |attached n e X - 0| ≤ Z := by simpa only [sub_zero] using hc.2 X hx hy
  exact (ht.change hv).weaken (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy) (sq_nonneg _)) hh) le_rfl)

theorem ap_blend (h : Ready n Q C T) (hw : Frame n a b) (he : 1 ≤ e)
    (hu : e * (8*Q) ≤ a) (hc : costs n e Q Z) :
    stable a b (fun p => divides e (n-p) * ZwsAudit.theta p * profile Q (n-p))
      (toll n * APfee n a b Q C Z) := by
  have hx : Q ≤ 8*Q := by omega
  have hp : 0 ≤ APfee n a b Q C Z := by
    have := h.ap.1
    have := hc.1
    unfold APfee apErr Tune.length
    positivity
  have hh := (ap_centered h hw he hu hc le_rfl hx).interpolate (descending n b)
    (ap_centered h hw he hu hc hx le_rfl) hp h.pos h.startQ h.Qle
  simp only [blend_affine] at hh
  simp only [sub_zero] at hh
  exact hh

#print axioms ap_identity
#print axioms ap_charge
#print axioms ap_blend

end ZwsAudit.Marked
end
