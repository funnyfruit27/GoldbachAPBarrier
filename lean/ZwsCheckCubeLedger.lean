import ZwsCheckCubeCases

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory SpectralChen
open ZwsAudit.Shell
open ZwsAudit.Screened hiding price
open ZwsAudit.Quarter (lights product bad Four light_primes product_dvd product_pos includes product_four four_cases coprime_here ticket)
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {φ : ℝ → ℝ}

def ink (n r p : ℕ) := if r ∣ n-p then logWeight p else 0
def ledger (n r : ℕ) (f : ℝ → ℝ) (z : ℝ) :=
  (r:ℝ) * (log n * ∑ p ∈ samples (n/2) (5*n/8),
    ink n r p * mask n (n-p) (endA n r) f z)

lemma ledger_box (n r : ℕ) (x : ℝ) (hf : Continuous φ) :
    ledger n r (box φ) x = box (ledger n r φ) x := by
  unfold ledger
  rw [box_mul,box_mul,box_sum _ _ (g:=fun p z => ink n r p * mask n (n-p) (endA n r) φ z)
    (fun p _ => continuous_const.mul (mask_cont n _ _ hf))]
  simp only [box_mul,mask_box _ _ _ _ hf]

lemma ledger_clip (n r : ℕ) (z : ℝ) : ledger n r clip z =
    (r:ℝ) * Quarter.price n r (endA n r+z) (endA n r+2*gap+z) := by
  unfold ledger Quarter.price
  congr 2
  refine sum_congr rfl fun p _ => ?_
  rw [mask_clip,ink]
  split <;> simp

lemma ledger_profile (n r : ℕ) :
    (r:ℝ) * price n r (endA n r) (endB n r) = box (box (ledger n r clip)) 0 := by
  have h : box (ledger n r clip) = ledger n r (box clip) :=
    funext fun x => (ledger_box n r x clip_cont).symm
  rw [h,← ledger_box n r 0 (box_cont clip_cont)]
  unfold ledger price
  congr 2
  refine sum_congr rfl fun p _ => ?_
  rw [ink]
  split
  · simp only [psi,cut,mask,add_zero,profile]
  · simp

lemma permitted_shift (hl : 0 < log n) (hr : r ∈ line n)
    (hz : Z ∈ Set.Icc (0:ℝ) (2*gap)) :
    Shell.Permitted n r gap (endA n r + Z) (endA n r + 2*gap + Z) := by
  have hg := Shell.gap_pos
  have ha := (ends hl hr).1
  obtain ⟨_,he,hb⟩ := ramp_bounds hl hr
  exact ⟨by linarith only [ha,hz.1],by linarith only [hg],by linarith only [he,hb,hz.2]⟩

lemma on_lines (hg : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ line n,
      |(r:ℝ) * price n r (endA n r) (endB n r)| ≤ ε * bench n := by
  filter_upwards [Shell.uniform_test hg Shell.gap_pos he,
      logNatTop.eventually (eventually_gt_atTop 0)] with n h hl ev r hr
  rw [ledger_profile]
  refine box_twice fun t ht => ?_
  rw [ledger_clip]
  exact h ev r hr _ _ (permitted_shift hl hr ht)

lemma cheap (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n →
      (∑ r ∈ line n, price n r (endA n r) (endB n r)) ≤ 7/10000 * bench n := by
  filter_upwards [on_lines hg (by norm_num : (0:ℝ)<1/1000),
    logNatTop.eventually (eventually_gt_atTop 0),line_mass,eventually_ge_atTop 72] with n h hw ha hn ev
  have h1 := hw
  calc
    _ ≤ ∑ r ∈ line n, 1/1000 * bench n * (r:ℝ)⁻¹ := by
      refine sum_le_sum fun r hr => ?_
      have hp : (0:ℝ) < r := by exact_mod_cast (x_line h1 hr).1.pos
      rw [← div_eq_mul_inv,le_div_iff₀ hp,mul_comm]
      exact (abs_le.mp (h ev r hr)).2
    _ = 1/1000 * bench n * Anchor.harmonic (line n) := by rw [Anchor.harmonic,mul_sum]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left ha (Hinge.bench_pos hn ev).le]

#print axioms cheap


#print axioms ledger_box
#print axioms ledger_profile
#print axioms on_lines

end ZwsAudit.Cube
end
