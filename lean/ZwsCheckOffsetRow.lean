import ZwsCheckOffsetOrdinary
import ZwsCheckBalanceRow
import ZwsCheckZeroCount

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Offset
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def marked (n r : ℕ) (V : Finset ℕ) := V.filter (fun p => r ∣ n-p)

theorem mark (n : ℕ) (U : Finset ℕ) (w : ℕ → ℝ) (hc : r.Coprime q) :
    AP n (marked n r U) w q = AP n U w (r*q) := by
  have hh (p) : r ∣ n-p ∧ q ∣ n-p ↔ r*q ∣ n-p :=
    ⟨fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2, fun h =>
    ⟨dvd_trans (dvd_mul_right r q) h,dvd_trans (dvd_mul_left q r) h⟩⟩
  simp only [AP,marked,filter_filter,hh]

theorem observed (hw : Window n a b) (h : GoodRows n a b C)
    (hr : r.Prime) (hq : 1 ≤ q) (hs : q < r) (hf : r*q ≤ a) :
    |AP n (marked n r (samples a b)) logWeight q -
      expected a b * localMass n r * localMass n q| ≤ C := by
  have hc := hr.coprime_iff_not_dvd.mpr (fun hd => hs.not_ge (Nat.le_of_dvd hq hd))
  rw [mark _ _ _ hc,mul_assoc,← mass_mult n hc]
  exact h b hw.sorted le_rfl (r*q) (Nat.mul_pos hr.pos hq) hf

theorem plain (hw : Window n a b) (hr : r.Prime) (hq : 1 ≤ q) (hs : q < r) :
    |AP n (marked n r (Ioc a b)) (fun _ => 1) q -
      expected a b / r * ordinary q| ≤ 2 := by
  have hc := hr.coprime_iff_not_dvd.mpr (fun hd => hs.not_ge (Nat.le_of_dvd hq hd))
  have he : (Ioc a b).filter (fun p => r*q ∣ n-p) =
      (Ioc a b).filter (fun p => p ≡ n [MOD r*q]) :=
    filter_congr fun p hp => (Nat.modEq_iff_dvd' ((mem_Ioc.mp hp).2.trans hw.ab.2.2)).symm
  rw [mark _ _ _ hc,AP,he,sum_const,nsmul_eq_mul,mul_one,ordinary,
    ← div_eq_mul_inv,div_div,← Nat.cast_mul]
  exact Zero.count_interval (Nat.mul_pos hr.pos hq) hw.sorted n

theorem plain_sieve (hw : Window n a b) (hr : r.Prime) (hsmall : Sieve.level L m < r)
    (hm : Sieve.budget m ≤ 1/2) (hx : 0 < L)
    (hP : ∀ p ∈ U, Nat.Prime p ∧ ltSum p ≤ L) :
    |sift n (marked n r (Ioc a b)) U (fun _ => 1) - expected a b / r * base U| ≤
      2*Sieve.budget m*(expected a b / r * base U) + Sieve.level L m * 2 := by
  have hf : 0 ≤ expected a b := sub_nonneg.mpr (Nat.cast_le.mpr hw.sorted)
  exact ordinary_sieve m hm hx hP (fun _ _ => zero_le_one) (by positivity : 0 ≤ expected a b / r)
    (by norm_num : (0:ℝ) ≤ 2) (fun q hq hs => plain hw hr hq (by exact_mod_cast hs.trans_lt hsmall))

theorem primes_sieve (hw : Window n a b) (ev : Even n) (h : GoodRows n a b C)
    (hc : 0 ≤ C) (hr : r.Prime) (hsmall : Sieve.level L m < r)
    (hfit : (r:ℝ) * Sieve.level L m ≤ a) (hm : Sieve.budget m ≤ 1/2) (hx : 0 < L)
    (hP : ∀ p ∈ U, Nat.Prime p ∧ ltSum p ≤ L) :
    |sift n (marked n r (samples a b)) U logWeight -
      expected a b * localMass n r * Sieve.density (localMass n) U| ≤
      2*Sieve.budget m*(expected a b * localMass n r * Sieve.density (localMass n) U) +
        Sieve.level L m * C := by
  have hf : 0 ≤ expected a b := sub_nonneg.mpr (Nat.cast_le.mpr hw.sorted)
  refine sieve_fundamental m hm hx hP ev (fun p _ => log_natCast_nonneg p)
    (mul_nonneg hf (mass_bounds ev hr).1) hc ?_
  intro q hq hs
  exact observed hw h hr hq (by exact_mod_cast hs.trans_lt hsmall) (by
    exact_mod_cast (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg r)).trans hfit)

#print axioms mark
#print axioms observed
#print axioms plain
#print axioms plain_sieve
#print axioms primes_sieve

end ZwsAudit.Offset
end
