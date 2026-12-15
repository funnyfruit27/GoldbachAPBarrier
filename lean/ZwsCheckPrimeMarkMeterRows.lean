import ZwsCheckPrimeMarkReserve

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma row_depth (hi : 14 ≤ i) (hz : 2 ≤ cut n i) :
    cut n i ^ (4*i+6) ≤ cut n 6 := by
  have hp : (4*i+6)*2^6 ≤ (2:ℕ)^i := by
    clear * - hi
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i h ih =>
      rw [pow_succ]
      omega
  have ha : (cut n i ^ (4*i+6))^(2^6) ≤ n := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (show 0 < cut n i by omega) hp).trans (brackets n i).1
  by_contra! h
  exact (brackets n 6).2.not_ge ((Nat.pow_le_pow_left (Nat.succ_le_of_lt h) _).trans ha)

lemma general_level (hz : 2 ≤ z) (i : ℕ) :
    Sieve.level (log z) i = ((z^(4*i+6):ℕ):ℝ) := by
  have ht : 0 < (z:ℝ) := by exact_mod_cast (by omega : 0 < z)
  rw [Sieve.level,Nat.cast_pow,show log z * (4*(i:ℝ)+6) = ((4*i+6:ℕ):ℝ) * log z by
    push_cast; ring,Real.exp_nat_mul,Real.exp_log ht]

lemma deep_sift (hg : GoodTheta C) (hc : 0 ≤ C) (hl : 1 ≤ log n) (ev : Even n)
    (hr : Nat.Prime r) (ha : 2 ≤ a) (hab : a ≤ b) (hb : r*b ≤ n)
    (hz : 2 ≤ z) (hs : z^(4*i+6) < r) (hf : z^(4*i+6) ≤ a)
    (hbu : Sieve.budget i ≤ 1/2) :
    |(∑ p ∈ survivors n r a b z, semiWeight r p) -
      ((Ioc a b).card:ℝ) * Sieve.density (localMass n) (head z)| ≤
      2*Sieve.budget i*(((Ioc a b).card:ℝ) * Sieve.density (localMass n) (head z)) +
        ((z^(4*i+6):ℕ):ℝ) * (2*C*apErr n) := by
  have hlz := Real.log_pos (show (1:ℝ) < z by exact_mod_cast hz)
  have hP : ∀ p ∈ head (z:ℝ), Nat.Prime p ∧ ltSum p ≤ log z := by
    intro p hp
    obtain ⟨hv,ht⟩ := (mem_head (Nat.cast_nonneg _)).mp hp
    exact ⟨ht,Real.log_le_log (by exact_mod_cast ht.pos) hv⟩
  have he := sieve_fundamental (n:=n) (F:=semis r a b)
    (w:=semiWeight r) (y:=((Ioc a b).card:ℝ)) (ε:=2*C*apErr n)
    i hbu hlz hP ev
    (fun _ _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _) (by unfold apErr; positivity)
    (fun q hq hx => by
      rw [general_level hz i] at hx
      have hx' := Nat.cast_le (α:=ℝ) |>.mp hx
      exact semi_ap hg hc hl hr ha hab hb hq (hx'.trans_lt hs) (hx'.trans hf))
  rw [general_level hz] at he
  exact he

lemma row_width (hr : Nat.Prime r) (hb : 32*r^2 ≤ n) :
    |(r:ℝ) * (Ioc (start n / r) (stop n / r)).card - (n:ℝ)/4| ≤ 4*r ∧
    (r:ℝ) * (Ioc (start n / r) (stop n / r)).card ≤ n := by
  have ht := (division_plot hr hb).2.1
  have h0 := Nat.mul_div_le (start n) r
  have h1 := Nat.mul_div_le (stop n) r
  have h2 := Nat.lt_mul_div_succ (start n) hr.pos
  have h3 := Nat.lt_mul_div_succ (stop n) hr.pos
  rw [mul_add,mul_one] at h2 h3
  have hw : 8*(start n) ≤ 3*n ∧ 3*n ≤ 8*(start n)+8 ∧ 8*(stop n) ≤ 5*n ∧
      5*n ≤ 8*(stop n)+7 := by unfold start stop;omega
  let T := r * (Ioc (start n / r) (stop n / r)).card
  have he : 4*T ≤ n+16*r ∧ n ≤ 4*T+16*r ∧ T ≤ n := by
    unfold T
    rw [Nat.card_Ioc,Nat.mul_sub]
    have := hr.two_le
    omega
  have hs : 4*(T:ℝ) ≤ n+16*r ∧ (n:ℝ) ≤ 4*T+16*r ∧ (T:ℝ) ≤ n := by exact_mod_cast he
  rw [← Nat.cast_mul,abs_le]
  exact ⟨⟨by linarith only [hs.2.1],by linarith only [hs.1]⟩,hs.2.2⟩

#print axioms row_depth
#print axioms general_level
#print axioms deep_sift
#print axioms row_width

end ZwsAudit.PrimeMark
end
