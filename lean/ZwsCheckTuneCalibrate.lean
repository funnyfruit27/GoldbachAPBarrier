import ZwsCheckTuneReady

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Tune
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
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

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma Ready.left (h : Ready n Q C T) (hw : Frame n a b) (hx : Q ≤ X) (hu : X ≤ 8*Q) :
    stable a b (fun p => ZwsAudit.theta p * factor X (n-p) - sigma n) (bill n a b Q C T) := by
  have hc := h.ap.1
  have hz : 0 ≤ C * apErr n := by unfold apErr; positivity
  have h0 : stable a b (fun p => ZwsAudit.theta p * factor X (n-p) - truncSigma n X)
      (X * envelope n ^ 2 * (C * apErr n)) :=
    fun _ ha hb => left_bound hw hz (h.ap.2 hw) (hu.trans (h.room hw)) ha hb
  refine (h0.change (h.approx _ hx hu)).weaken (add_le_add ?_ le_rfl)
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (sq_nonneg _)) hz) (le_add_of_nonneg_right
      (by positivity))

lemma Ready.pair (h : Ready n Q C T) (hw : Frame n a b) (hx : Q ≤ X) (hu : X ≤ 8*Q)
    (hy : Q ≤ Y) (hv : Y ≤ 8*Q) :
    stable a b (fun p => factor X (n-p) * factor Y p - sigma n) (bill n a b Q C T) := by
  have ht := hw.ab.2.2
  have hc := h.ap.1
  have h0 : stable a b (fun p => factor X (n-p) * factor Y p - truncSigma n (min X Y))
      (X * envelope n ^ 2 * (Y * envelope n ^ 2 * 2)) :=
    fun _ ha hb => pair_bound h.pos ha (hb.trans ht) (hu.trans h.limit) (hv.trans h.limit)
  refine (h0.change (h.approx _ (le_min hx hy) ((min_le_left _ _).trans hu))).weaken
    (add_le_add ?_ le_rfl)
  refine le_trans ?_ (le_add_of_nonneg_left (by unfold apErr; positivity))
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv)
      (sq_nonneg _)) (by norm_num)) (by positivity) (by positivity)

def toll (n : ℕ) := 49 * envelope n

theorem Ready.mixed (h : Ready n Q C T) (hw : Frame n a b) :
    stable a b (fun p => ZwsAudit.theta p * profile Q (n-p) - sigma n)
      (toll n * bill n a b Q C T) := by
  have hx : Q ≤ 8*Q := by omega
  have he := (h.left hw le_rfl hx).interpolate (descending n b) (h.left hw hx le_rfl)
    (h.cost_nn _ _) h.pos h.startQ h.Qle
  simp only [blend_affine] at he
  exact he

theorem Ready.half (h : Ready n Q C T) (hw : Frame n a b) (hx : Q ≤ X) (hu : X ≤ 8*Q) :
    stable a b (fun p => factor X (n-p) * profile Q p - sigma n)
      (toll n * bill n a b Q C T) := by
  have hy : Q ≤ 8*Q := by omega
  have he := (h.pair hw hx hu le_rfl hy).interpolate (ascending hw.ab.2.2)
    (h.pair hw hx hu hy le_rfl) (h.cost_nn _ _) h.pos h.startQ h.Qle
  simp only [blend_affine,id_eq] at he
  exact he

theorem Ready.both (h : Ready n Q C T) (hw : Frame n a b) :
    stable a b (fun p => profile Q p * profile Q (n-p) - sigma n)
      (toll n * (toll n * bill n a b Q C T)) := by
  have hx : Q ≤ 8*Q := by omega
  have hu : 0 ≤ toll n := mul_nonneg (by norm_num) (env_nn n)
  have h1 := h.half hw le_rfl hx
  have h2 := h.half hw hx le_rfl
  simp only [mul_comm _ (profile Q _)] at h1 h2
  have he := h1.interpolate (descending n b) h2
    (mul_nonneg hu (h.cost_nn _ _)) h.pos h.startQ h.Qle
  simp only [blend_affine] at he
  exact he

#print axioms Ready.left
#print axioms Ready.pair
#print axioms Ready.mixed
#print axioms Ready.both

end ZwsAudit.Tune
end
