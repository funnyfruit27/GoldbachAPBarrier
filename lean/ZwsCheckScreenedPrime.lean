import ZwsCheckOffsetMain
import ZwsCheckHingeRow

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Screened
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
open ZwsAudit.Hinge
open ZwsAudit.Cap
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem log_prime_interval (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t x : ℝ, 1/10 ≤ t → t ≤ x →
    ∑ r ∈ factorsAt n t x, Real.log r / (r:ℝ) ≤ (x-t+ε)*Real.log n := by
  obtain ⟨_,_,C,_,_,h⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  filter_upwards [(large_level (show 0 < (1/10:ℝ) by norm_num)).eventually (eventually_ge_atTop 3),eventually_ge_atTop 2,
    logNatTop.eventually (eventually_ge_atTop ((2*C+Real.log 2)/ε))] with n hh₀ hn h2 t x ht hx
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1 : 3 ≤ Cap.level n t := hh₀.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 ht))
  have h3 : Cap.level n t ≤ Cap.level n x := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 hx)
  have ht' := h1.trans h3
  have hs : primesTo (Cap.level n t) ⊆ primesTo (Cap.level n x) :=
    filter_subset_filter _ (Icc_subset_Icc le_rfl h3)
  have h0 (d : ℕ) (hd : 3 ≤ d) : |(∑ p ∈ primesTo d, Real.log p / (p:ℝ)) - Real.log d| ≤ C := by
    refine le_trans (le_of_eq ?_) (h d hd).1
    congr 3
    ext i
    simp only [primesTo,mem_filter]
  have hw := (abs_le.mp (h0 _ ht')).2
  have hv := (abs_le.mp (h0 _ h1)).1
  have hp := (log_cap hn (by omega : 1 ≤ Cap.level n t)).2
  have hq := (log_cap hn (by omega : 1 ≤ Cap.level n x)).1
  have hh := (div_le_iff₀ he).mp h2
  refine (sum_le_sum_of_subset_of_nonneg (row_subset n t x) ?_).trans ?_
  swap
  · rw [sum_sdiff_eq_sub hs]
    linarith only [hw,hv,hp,hq,hh]
  intro r hr _
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_filter.mp
    (Finset.mem_sdiff.mp hr).1).2.pos)) (Nat.cast_nonneg _)

#print axioms log_prime_interval

def left : ℝ := 4995/10000
def right : ℝ := 4999/10000
def width := right-left
def ambient (n : ℕ) := Offset.active n
def stripPrime (n : ℕ) := Cap.factorsAt n (17/100) (33/100)

lemma width_exact : width = 1/2500 := by norm_num [width,left,right]
lemma width_pos : 0 < width := by rw [width_exact];norm_num
lemma strip_sub (hn : 1 ≤ n) : stripPrime n ⊆ ambient n := by
  intro p hp
  obtain ⟨h1,h2,h3,h4⟩ := in_factors.mp hp
  exact in_factors.mpr ⟨h1,h2,h3.trans (Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ n by exact_mod_cast hn) (by norm_num : (33/100:ℝ) ≤ 499/1000)),h4⟩

lemma coordinate_le {t : ℝ} (hl : 0 < log n) (hr : 1 ≤ r) :
    coordinate n r ≤ t ↔ (r:ℝ) ≤ (n:ℝ)^t := by
  rw [← in_range hl hr,Hinge.cutoff,mem_Icc,and_iff_right hr,Nat.le_floor_iff (by positivity)]

lemma ambient_spec (hl : 0 < log n) (hr : r ∈ ambient n) :
    r.Prime ∧ 17/100 < coordinate n r ∧ coordinate n r ≤ 499/1000 ∧ n.Coprime r := by
  obtain ⟨h1,h2,h3,h4⟩ := in_factors.mp hr
  exact ⟨h1,not_le.mp (mt (coordinate_le hl h1.pos).mp h2.not_ge),
    (coordinate_le hl h1.pos).mpr h3,h4⟩

lemma strip_spec (hl : 0 < log n) (hr : r ∈ ambient n) :
    r ∈ stripPrime n ↔ coordinate n r ≤ 33/100 := by
  obtain ⟨h1,h2,_,h4⟩ := in_factors.mp hr
  rw [stripPrime,in_factors,coordinate_le hl h1.pos]
  exact ⟨fun h => h.2.2.1,fun h => ⟨h1,h2,h,h4⟩⟩

theorem strip_mass :
    ∀ᶠ n : ℕ in atTop, Anchor.harmonic (stripPrime n) ≤ 665/1000 := by
  filter_upwards [Flip.upper_recip (show (0:ℝ) < 17/100 by norm_num)
    (show (17/100:ℝ) ≤ 33/100 by norm_num) (by norm_num : (0:ℝ)<1/10000)]
    with n h
  refine h.trans ?_
  have he : (33/100:ℝ)/(17/100) ≤ exp (6649/10000) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 6649/10000) 6)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  linarith only [(Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<(33/100)/(17/100))).mpr he]

#print axioms coordinate_le
#print axioms ambient_spec
#print axioms strip_mass

end ZwsAudit.Screened
end
