import ZwsCheckScreenedRoot
import ZwsCheckScreenedAP

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Screened
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
open ZwsAudit.Hinge

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def bend (n r m : ℕ) (z : ℝ) :=
  ∑ d ∈ (root n m).divisors, mob d * ramp (z-coordinate n r) (coordinate n d)
def factor (n r d : ℕ) :=
  (ramp (right-coordinate n r) (coordinate n d) -
    ramp (left-coordinate n r) (coordinate n d))/width
def weight (n r m : ℕ) :=
  ∑ d ∈ (root n m).divisors, mob d * factor n r d
def signals (n r m : ℕ) := if r ∣ m then weight n r m else 0

lemma weight_eq (n r m : ℕ) :
    weight n r m = (bend n r m right - bend n r m left)/width := by
  rw [weight,bend,bend,← sum_sub_distrib,sum_div]
  exact sum_congr rfl (fun d _ => by unfold factor;ring)

lemma factor_range (n r d : ℕ) : 0 ≤ factor n r d ∧ factor n r d ≤ 1 := by
  rw [factor,div_le_iff₀ width_pos,le_div_iff₀ width_pos]
  have hw := width_pos
  unfold width at *
  unfold ramp
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

lemma early (ht : coordinate n r + coordinate n d ≤ left) :
    factor n r d = 1 := by
  have hw := width_pos
  unfold width at hw
  rw [factor,ramp,ramp,max_eq_right (by linarith),max_eq_right (by linarith),
    div_eq_iff width_pos.ne',width]
  ring

lemma unit (hl : 0 < log n) (hr : r ∈ ambient n) :
    factor n r 1 = 1 := by
  apply early
  have h := (ambient_spec hl hr).2.2.1
  simpa only [show coordinate n 1 = 0 by simp [coordinate],add_zero] using
    h.trans (by norm_num [left] : (499/1000:ℝ) ≤ left)

theorem short_bend (hl : 0 < log n) (hm : 0 < m) (r : ℕ) (z : ℝ) :
    log n * bend n r m z =
      ∑ d ∈ (smoothSet n (z-coordinate n r)).filter (fun d => d ∣ m),
        Hinge.coeff n (z-coordinate n r) d := by
  let y := z-coordinate n r
  have h1 : (smoothSet n y).filter (fun d => d ∣ m) ⊆ m.divisors.filter (Smooth n) := by
    intro d hd
    obtain ⟨h,hd⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩,(mem_filter.mp h).2⟩
  rw [bend,← root_sum hm (fun d => ramp (z-coordinate n r) (coordinate n d)),mul_sum,
    ← sum_subset h1]
  · refine sum_congr rfl fun d hd => ?_
    have h := (mem_filter.mp (mem_filter.mp hd).1).1
    have hd1 := (mem_Icc.mp h).1
    rw [ramp,max_eq_right (sub_nonneg.mpr ((in_range hl hd1).mp h)),Hinge.coeff,coordinate,coordinate]
    field_simp
  intro d hd he
  obtain ⟨hd,hf⟩ := mem_filter.mp hd
  have hd1 := Nat.pos_of_mem_divisors hd
  have hh : y ≤ coordinate n d := le_of_not_ge fun h => he
    (mem_filter.mpr ⟨mem_filter.mpr ⟨(in_range hl hd1).mpr h,hf⟩,(Nat.mem_divisors.mp hd).1⟩)
  rw [ramp,max_eq_left (sub_nonpos.mpr hh),mul_zero,mul_zero]

#print axioms weight_eq
#print axioms factor_range
#print axioms unit
#print axioms short_bend

end ZwsAudit.Screened
end
