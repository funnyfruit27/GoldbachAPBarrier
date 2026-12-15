import ZwsCheckOffsetRow
import ZwsCheckOffsetDensity
import ZwsCheckOffsetError
import ZwsCheckBalanceCentre

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Offset
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def candidates (n r : ℕ) := marked n r (Ioc (n/2) (5*n/8))
def pulses (n r : ℕ) := marked n r (samples (n/2) (5*n/8))

def countAll (n r : ℕ) := sift n (candidates n r) (teeth n) (fun _ => 1)
def countPr (n r : ℕ) := sift n (pulses n r) (teeth n) logWeight

def prediction (n r : ℕ) := expected (n/2) (5*n/8) *
  localMass n r * massPrime n

def ordinaryPrediction (n r : ℕ) := expected (n/2) (5*n/8) / r * massAll n

def raw (n r : ℕ) := log n * (countPr n r - sigma n * countAll n r)

theorem assemble (hn : 72 ≤ n) (ev : Even n) (hr : r ∈ active n)
    (hs : Cap.scale r ≤ 1+cost) (hc : Cap.closeProduct (teeth n) cost)
    (hu : log n * massAll n ≤ 250000)
    (ha : |countPr n r - prediction n r| ≤
      2*Sieve.budget 50*prediction n r + depth n * C)
    (hb : |countAll n r - ordinaryPrediction n r| ≤
      2*Sieve.budget 50*ordinaryPrediction n r + depth n * 2)
    (he : (r:ℝ)*log n * (depth n * C + sigma n*(depth n * 2)) ≤ 1/10000 * bench n) :
    (r:ℝ)*raw n r ≤ 1/5000 * bench n := by
  have hσ := zero_le_one.trans (sigma_ge (by omega : 2 ≤ n) ev)
  have hl := Real.log_natCast_nonneg n
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp ha).2
    (show 0 ≤ (r:ℝ)*log n by positivity)
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hb).1
    (show 0 ≤ (r:ℝ)*log n*sigma n by positivity)
  have h3 := expected_cap hn ev hr hs hc hu
  unfold prediction at h1
  unfold ordinaryPrediction at h2
  rw [raw]
  linarith only [h1,h2,h3,he]

theorem uniform (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ active n,
      (r:ℝ)*raw n r ≤ 1/5000 * bench n := by
  obtain ⟨K,hK,h⟩ := Balance.rows hg
  have hm : Sieve.budget 50 ≤ 1/2 := allowance.trans (by norm_num)
  filter_upwards [whole_window,eventually_ge_atTop 72,at_cap.eventually (eventually_gt_atTop 1),
    fits,base_upper,Cap.scale_at_large cost_pos (by norm_num : (0:ℝ)<17/100) (499/1000),
    at_cap.eventually (ratio_ready cost_pos),total_error hK.le]
    with n hw hn hl hf hu hs hc he ev r hr
  have hw' := (hw ev).1
  have hd := depth_small (by omega) hr
  have hp := (Cap.in_factors.mp hr).1
  have he0 : 0 ≤ K*apErr n := by unfold apErr;positivity
  exact assemble hn ev hr (hs r hr) hc hu
    (primes_sieve (m:=50) (L:= log (cap n)) hw' ev (h hw') he0 hp hd
      (hf hw' r hr) hm (Real.log_pos hl) (prime_set n))
    (plain_sieve (m:=50) (L:= log (cap n)) hw' hp hd hm (Real.log_pos hl) (prime_set n))
    (he ev r hr)

#print axioms assemble
#print axioms uniform

end ZwsAudit.Offset
end
