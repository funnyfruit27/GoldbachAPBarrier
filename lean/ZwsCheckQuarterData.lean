import ZwsCheckScreenedSelect

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quarter
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
open ZwsAudit.Hinge
open ZwsAudit.Screened
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def pool (n : ℕ) :=
  (Icc (n-5*n/8) ((n-1)/2)).filter (fun m => (n-m).Prime ∧ 1 < m ∧ n < m.minFac^4)

def Input (n : ℕ) := 21/50 * bench n ≤ Gate.amount n (pool n)
def Supply := ∀ᶠ n : ℕ in atTop, Even n → Input n

def line (n : ℕ) := Cap.factorsAt n (1/4) (499/1000)
def mid (n : ℕ) := Cap.factorsAt n (1/4) (1/2)
def rim (n : ℕ) := mid n \ line n

lemma pool_sub (n : ℕ) : pool n ⊆ Gate.pool n := by
  intro m h
  obtain ⟨hi,hp,hm,hf⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hi,hp,hm,hf.trans_le
    (Nat.pow_le_pow_right (Nat.minFac_pos _) (by decide : 4 ≤ 6))⟩

lemma above (h : m ∈ pool n) : (n:ℝ)^(1/4:ℝ) < m.minFac := by
  have hh := (mem_filter.mp h).2.2.2
  by_contra! hu
  have hz := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 4
  rw [← Real.rpow_mul_natCast (by positivity),show (1/4:ℝ)*(4:ℕ)=1 by norm_num,
    Real.rpow_one] at hz
  exact hh.not_ge (by exact_mod_cast hz)

lemma below_four (h : m ∈ pool n) : m.primeFactorsList.length ≤ 3 := by
  have hm := (Gate.pool_info (pool_sub n h)).1
  have ht := (Gate.pool_info (pool_sub n h)).2.1
  have hh := (mem_filter.mp h).2.2.2
  by_contra! he
  have hk := Anchor.least_power hm (show 4 ≤ m.primeFactorsList.length by omega)
  omega

lemma in_line (hn : 1 ≤ n) : line n ⊆ ambient n := by
  intro r hr
  obtain ⟨hp,hq,hs,hc⟩ := Cap.in_factors.mp hr
  exact Cap.in_factors.mpr ⟨hp,lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ n by exact_mod_cast hn) (by norm_num)) hq,hs,hc⟩

lemma line_mid (hn : 1 ≤ n) : line n ⊆ mid n := by
  intro r hr
  obtain ⟨hp,hq,hs,hc⟩ := Cap.in_factors.mp hr
  exact Cap.in_factors.mpr ⟨hp,hq,hs.trans (Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ n by exact_mod_cast hn) (by norm_num)),hc⟩

lemma rim_sub (hn : 1 ≤ n) : rim n ⊆ Offset.far n := by
  intro r hr
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hr
  obtain ⟨hp,hq,hs,hc⟩ := Cap.in_factors.mp ha
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨Cap.in_factors.mpr ⟨hp,?_,hs,hc⟩,?_⟩,?_⟩
  · exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hh (by norm_num)) hq
  · exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hh (by norm_num)) hq
  exact fun h => hb (Cap.in_factors.mpr ⟨hp,hq,(Cap.in_factors.mp h).2.2.1,hc⟩)

#print axioms above
#print axioms below_four
#print axioms in_line
#print axioms rim_sub

end ZwsAudit.Quarter
end
