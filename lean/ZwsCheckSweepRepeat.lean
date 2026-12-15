import ZwsCheckSweepTiny

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

theorem repeated (i : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
      ∀ {k F w}, Allowed n i k F → disk F w →
      |signedTest F w n (modest n i a b) - signedTest F w n (refined n i a b)| ≤
        ε * capacityAt n := by
  filter_upwards [cut_large i 2 (2*combined i/ε),cut_large i 0 1,
    eventually_ge_atTop 4096,logNatTop.eventually (eventually_ge_atTop 1)]
    with n hh hz hn hl ev a b hw k F w hf hd
  rw [pow_zero,mul_one] at hz
  have hp : 0 < (cut n i:ℝ) := zero_lt_one.trans_le hz
  have hx : (n:ℝ) ≤ capacityAt n :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (sigma_ge (by omega) ev)
  refine (sample_bound hn hl hw hf hd (show refined n i a b ⊆ modest n i a b
    from filter_subset ..) (Subset.refl _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (count_dropped hn (by exact_mod_cast hz) hw) (sq_nonneg _)) (combined_pos i).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx he.le)
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at hh
  field_simp
  linarith only [hh]

theorem refined_test (g : Global) (k : ℕ) (he : 0 < ε) :
    ∃ t : ℕ, 20 ≤ t ∧ ∀ i : ℕ, t ≤ i → ∀ᶠ n : ℕ in atTop, Even n →
      ∀ a b, Piece n a b → ∀ F w, Allowed n i k F → disk F w →
      |signedTest F w n (refined n i a b)| ≤ ε * capacityAt n := by
  have hh : 0 < ε/2 := by positivity
  obtain ⟨t,ht,h⟩ := modest_test g k hh
  refine ⟨t,ht,?_⟩
  intro i hi
  filter_upwards [h i hi,repeated i hh] with n ha hb ev a b hw F w hf hd
  have hx := abs_sub_le (0:ℝ) (signedTest F w n (modest n i a b))
    (signedTest F w n (refined n i a b))
  simp only [zero_sub,abs_neg] at hx
  exact hx.trans ((add_le_add (ha ev a b hw F w hf hd) (hb ev a b hw hf hd)).trans_eq (by ring))

#print axioms refined_test

end ZwsAudit.Sweep
end
