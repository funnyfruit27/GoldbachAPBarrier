import ZwsCheckQuarterLaw

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quarter
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open ZwsAudit.Screened
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def cut (n : ℕ) (α β : ℝ) (d : ℕ) :=
  (ramp β (coordinate n d)-ramp α (coordinate n d))/(β-α)
def psi (n : ℕ) (α β : ℝ) (m : ℕ) :=
  ∑ d ∈ m.divisors, mob d * cut n α β d
def price (n r : ℕ) (α β : ℝ) :=
  log n * ∑ p ∈ samples (n/2) (5*n/8), logWeight p *
    (if r ∣ n-p then psi n α β (n-p) else 0)
def Permitted (n r : ℕ) (δ α β : ℝ) : Prop :=
  δ ≤ α ∧ δ ≤ β-α ∧ coordinate n r + β ≤ right

lemma psi_eq (n m : ℕ) (α β : ℝ) :
    psi n α β m = (Hinge.mark n (ramp β) m - Hinge.mark n (ramp α) m) / (β-α) := by
  rw [psi,Hinge.mark,Hinge.mark,← sum_sub_distrib,sum_div]
  exact sum_congr rfl fun _ _ => by unfold cut;ring

lemma cut_range (n d : ℕ) (hh : α < β) : 0 ≤ cut n α β d ∧ cut n α β d ≤ 1 := by
  rw [cut,div_le_iff₀ (sub_pos.mpr hh),le_div_iff₀ (sub_pos.mpr hh)]
  simp only [ramp,max_def]
  split_ifs <;> constructor <;> linarith

lemma first (hh : α < β) (hd : coordinate n d ≤ α) : cut n α β d = 1 := by
  rw [cut,ramp,ramp,max_eq_right (by linarith),max_eq_right (by linarith),
    div_eq_iff (sub_pos.mpr hh).ne']
  ring

lemma last (hh : α < β) (hd : β ≤ coordinate n d) : cut n α β d = 0 := by
  rw [cut,ramp,ramp,max_eq_left (by linarith),max_eq_left (by linarith)]
  simp

lemma cut_one (n : ℕ) (ha : 0 ≤ α) (hh : α < β) : cut n α β 1 = 1 :=
  first hh (by simpa [coordinate] using ha)

theorem price_eq (hw : Window n (n/2) (5*n/8)) (hr : r ∈ line n)
    (hh : α < β) (hb : coordinate n r + β ≤ right) :
    price n r α β =
    (channel n (n/2) (5*n/8) r β - channel n (n/2) (5*n/8) r α)/(β-α) := by
  rw [price,channel_eq hw hr hb,channel_eq hw hr (show coordinate n r + α ≤ right by linarith),
    ← sum_sub_distrib,sum_div,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [psi_eq]
  split <;> ring

theorem uniform_test (hg : Global) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ line n, ∀ α β : ℝ, Permitted n r δ α β →
      |(r:ℝ) * price n r α β| ≤ ε * bench n := by
  filter_upwards [uniform_value hg hd (show 0 < ε*δ/2 by positivity),
    whole_window,eventually_ge_atTop 72] with n h hw hn ev r hr α β hp
  obtain ⟨ha,hh,hb⟩ := hp
  have h1 := h ev r hr β (by linarith only [hd,ha,hh]) hb
  have h2 := h ev r hr α ha (by linarith only [hh,hb,hd])
  have h3 := hd.trans_le hh
  have h4 := mul_le_mul_of_nonneg_left hh (mul_nonneg he.le (Hinge.bench_pos hn ev).le)
  rw [price_eq (hw ev).1 hr (sub_pos.mp h3) hb,← mul_div_assoc,abs_div,abs_of_pos h3,
    div_le_iff₀ h3,abs_le]
  obtain ⟨h5,h6⟩ := abs_le.mp h1
  obtain ⟨h7,h8⟩ := abs_le.mp h2
  constructor <;> linarith only [h4,h5,h6,h7,h8]

#print axioms psi_eq
#print axioms cut_range
#print axioms price_eq
#print axioms uniform_test

end ZwsAudit.Quarter
end
