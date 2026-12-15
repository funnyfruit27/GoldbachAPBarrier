import ZwsCheckSweepRepeat

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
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

theorem away (hi : 4 ≤ i) (he : 0 < ε) :
    ∃ t : ℕ, 2 ≤ t ∧ ∀ j : ℕ, t ≤ j → ∀ᶠ n : ℕ in atTop, Even n →
      ∀ a b, Piece n a b → ∀ {k F w}, Allowed n i k F → disk F w →
      |signedTest F w n (refined n i a b) - signedTest F w n (kept n i j a b)| ≤
        ε * capacityAt n := by
  have hc := combined_pos i
  obtain ⟨t,ht,h⟩ := fringe_small hi (div_pos he hc)
  refine ⟨t,ht,?_⟩
  intro j hj
  filter_upwards [h j hj,eventually_ge_atTop 4096,
    logNatTop.eventually (eventually_ge_atTop 1)] with n h1 hn hl ev a b hw k F w hf hd
  have hs : refined n i a b \ kept n i j a b =
      fringe (standard n) (cut n j) (refined n i a b) := by
    ext q
    simp only [kept,Finset.mem_sdiff,fringe,mem_filter]
    tauto
  have ht := h1 ev (refined n i a b) (fun _ hp => both_here hp)
    (fun _ hp => (mem_filter.mp hp).2.1)
  refine (sample_bound hn hl hw hf hd (show kept n i j a b ⊆ refined n i a b
    from filter_subset ..) (filter_subset ..)).trans ?_
  rw [hs]
  exact (mul_le_mul_of_nonneg_right ht hc.le).trans_eq
    (by rw [mul_right_comm,div_mul_cancel₀ _ hc.ne'])

lemma typical_test (hi : 4 ≤ i) (j : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, ∀ {k F w}, Allowed n i k F → disk F w →
      |signedTest F w n (kept n i j a b) - testSum F w n (kept n i j a b) (modelValue n)| ≤
        ε * capacityAt n := by
  have hm := positive_signal i
  have hr := room_pos i
  let δ := ε/(maxSignal i * room i)
  have hd : 0 < δ := by unfold δ;positivity
  filter_upwards [typical i j hd,eventually_ge_atTop 2,cut_large i 0 4]
    with n h hn hz ev a b k F w hf hw
  rw [pow_zero,mul_one] at hz
  have hx := kept_price (j:=j) (a:=a) (b:=b) hi hn ev (by exact_mod_cast hz)
  rw [signedTest,testSum,testSum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (p) (hp : p ∈ kept n i j a b) :
      |testAt F w n p * baseValue n (standard n) p - testAt F w n p * modelValue n p| ≤
      log n ^ 2 * (maxSignal i * δ) := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul (test_cap hf hw (mem_filter.mp (mem_filter.mp hp).1).1)
      (each_error (h a b p hp)) (abs_nonneg _) hm.le).trans_eq (by ring)
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ maxSignal i * δ)).trans_eq ?_
  unfold δ
  field_simp

#print axioms away
#print axioms typical_test

end ZwsAudit.Sweep
end
