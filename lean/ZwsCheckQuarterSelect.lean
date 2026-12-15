import ZwsCheckQuarterHeavy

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

def floorExp : ℝ := 1001/4000

def rows (n : ℕ) :=
  (high n).filter (fun (r : ℕ) => (n:ℝ)^floorExp < r)

def big (n m : ℕ) := m.primeFactors.filter (fun p => floorExp < coordinate n p)

lemma big_iff : p ∈ big n m ↔ p.Prime ∧ p ∣ m ∧ m ≠ 0 ∧ floorExp < coordinate n p := by
  simp only [big,mem_filter,Nat.mem_primeFactors,and_assoc]

lemma in_high (hr : r ∈ rows n) : r ∈ high n := (mem_filter.mp hr).1
lemma row_line (hr : r ∈ rows n) : r ∈ line n := (mem_filter.mp (in_high hr)).1
lemma row_floor (hl : 0 < log n) (hr : r ∈ rows n) : floorExp < coordinate n r := by
  have hp := (Cap.in_factors.mp (row_line hr)).1
  exact lt_of_not_ge fun ht => (mem_filter.mp hr).2.not_ge ((coordinate_le hl hp.pos).mp ht)

theorem select_rows :
    ∀ᶠ n : ℕ in atTop, 1/450 < Anchor.harmonic (high n) →
      1/850 < Anchor.harmonic (rows n) ∧
      (n:ℝ)^floorExp/850 < ((rows n).card:ℝ) := by
  filter_upwards [Flip.upper_recip (by norm_num : (0:ℝ)<1/4)
    (by norm_num [floorExp] : (1/4:ℝ)≤floorExp)
    (by norm_num : (0:ℝ)<1/100000),eventually_ge_atTop 1] with n h hn hh
  have hs : high n \ rows n ⊆ Cap.factorsAt n (1/4) floorExp := by
    intro r hr
    obtain ⟨hr,he⟩ := mem_sdiff.mp hr
    obtain ⟨hp,hq,_,hc⟩ := Cap.in_factors.mp (mem_filter.mp hr).1
    exact Cap.in_factors.mpr ⟨hp,hq,le_of_not_gt (fun he' => he (mem_filter.mpr ⟨hr,he'⟩)),hc⟩
  have h1 := (Anchor.harm_le hs).trans h
  have h2 : Anchor.harmonic (high n) = Anchor.harmonic (high n \ rows n) +
      Anchor.harmonic (rows n) := (sum_sdiff (filter_subset _ _)).symm
  have h3 := Real.log_le_sub_one_of_pos (by norm_num [floorExp] : 0 < floorExp / (1/4))
  have h4 : 1/850 < Anchor.harmonic (rows n) := by
    have h0 : log (floorExp/(1/4)) ≤ 1/1000 := h3.trans (by norm_num [floorExp])
    linarith only [hh,h1,h2,h0]
  have h5 : (n:ℝ)^floorExp * Anchor.harmonic (rows n) ≤ (rows n).card := by
    rw [Anchor.harmonic,mul_sum]
    refine le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) ?_) (by simp)
    intro r hr
    have hx := (mem_filter.mp hr).2
    have hp : (0:ℝ)<r := lt_of_le_of_lt (by positivity) hx
    rw [← div_eq_mul_inv,div_le_iff₀ hp,one_mul]
    exact hx.le
  have ha : (0:ℝ) < n := by exact_mod_cast hn
  exact ⟨h4,by linarith only [h5,mul_lt_mul_of_pos_left h4 (by positivity : 0 < (n:ℝ)^floorExp)]⟩

#print axioms row_floor
#print axioms select_rows

end ZwsAudit.Quarter
end
