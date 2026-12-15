import ZwsCheckRougherProjection

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def divides (e m : ℕ) : ℝ := if e ∣ m then 1 else 0

lemma test_exact (he : 1 ≤ e) (hx : e ≤ X) (n p : ℕ) :
    divides e (n-p) * factor X p - localMass n e =
      block X (fun d => Coupled.delta n e d p) := by
  rw [factor,← projection n he hx,block_scale,block_sub]
  apply congrArg (block X)
  funext d
  simp only [divides,Coupled.delta,pairMask]
  split_ifs <;> simp_all

lemma prime_exact (e n p : ℕ) :
    divides e (n-p) * ZwsAudit.theta p - localMass n e = Quint.residual n e p := by
  unfold divides Quint.residual sample ZwsAudit.theta logWeight
  split_ifs <;> simp_all

def testCost (n Q : ℕ) := ((8*Q:ℕ):ℝ) * envelope n ^ 2 * 2

theorem test_count (he : 1 ≤ e) (hx : e ≤ X) (hy : X ≤ 8*Q)
    (hn : 1 ≤ n) (hu : 8*Q ≤ n) (hb : b ≤ n) :
    stable a b (fun p => divides e (n-p) * factor X p - localMass n e)
      (testCost n Q) := by
  intro j ha hj
  simp_rw [test_exact he hx]
  rw [block_swap X (Ioc a j) (fun p d => Coupled.delta n e d p)]
  exact (block_bound hn (hy.trans hu) (by norm_num : (0:ℝ) ≤ 2)
    (fun _ hd => crt_count he (mem_Icc.mp hd).1 ha (hj.trans hb))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy)
      (sq_nonneg _)) (by norm_num))

def testCharge (n Q : ℕ) (C : ℝ) := toll n * testCost n Q + C * apErr n

theorem rest_count (h : Ready n Q C T) (hw : Frame n a b) (he : 1 ≤ e) (hu : e ≤ Q) :
    stable a b (fun p => divides e (n-p) * rest Q p) (testCharge n Q C) := by
  have hx : Q ≤ 8*Q := by omega
  have h1 := test_count he hu hx h.pos h.limit hw.ab.2.2 (a:=a)
  have h2 := test_count he (hu.trans hx) le_rfl h.pos h.limit hw.ab.2.2 (a:=a)
  have h3 := h1.interpolate (ascending hw.ab.2.2) h2 (by unfold testCost;positivity)
    h.pos h.startQ h.Qle
  simp only [blend_affine,id_eq] at h3
  have h4 : stable a b (fun p => divides e (n-p) * ZwsAudit.theta p - localMass n e)
      (C * apErr n) := by
    intro j ha hb
    simp only [prime_exact,first_rows ha]
    exact h.ap.2 hw j ha hb e he (hu.trans (hx.trans (h.room hw)))
  have hh := h3.sub h4
  simp only [sub_sub_sub_cancel_right,← mul_sub] at hh
  exact hh

#print axioms test_count
#print axioms rest_count

end ZwsAudit.Rougher
end
