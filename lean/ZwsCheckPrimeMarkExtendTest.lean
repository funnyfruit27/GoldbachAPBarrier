import ZwsCheckPrimeMarkExtendGrid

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

lemma economy_ready (g : Global) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ C T, Ready n (standard n) C T ∧ Economy n (cut n k) C := by
  obtain ⟨C,hC,hc⟩ := Coupled.aprime g
  filter_upwards [set_mark g (by norm_num : (0:ℝ) < 1),eventually_ge_atTop 4096,
    economy_at hC.le k] with n hh hn ht ev
  obtain ⟨Z,T,h,_⟩ := hh ev (standard n) (standard_scale hn).ok
  exact ⟨C,T,⟨h.big,h.high,h.startQ,h.small,⟨hC,hc⟩,h.nn,h.approx⟩,ht⟩

theorem long_test (g : Global) (k A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ i h, TestRange n i h k A →
    ∀ D E, LongBox n D E (cut n k) → ∀ a b, Piece n a b →
    ∀ F w, F ⊆ longGrid D E (cut n k) → (∀ v ∈ F, goodIndex (cut n i) v) → disk F w →
      |signedTest F w n (cleanCore n (cut n i) h a b)| ≤ ε * logUnit n A := by
  obtain ⟨C,hC,h⟩ := tail_uniform
  filter_upwards [economy_ready g k,
    eventually_ge_atTop 4096,logNatTop.eventually (eventually_ge_atTop 1),
    logNatTop.eventually (eventually_ge_atTop ((1+3*C+2*factorFee)/ε)),
    dyad_grows.eventually (eventually_ge_atTop 1),h,basic_cost (A+1) k]
    with n hh hn hL hε hs ht hb ev i r hr D E hg a b hw F w hv hf hd
  have hn' : 2 ≤ n := by omega
  obtain ⟨hc,_,hp⟩ := price_fit hr.1 hL hs
  have ha := limit_gate hc.1 hr.2.1
  obtain ⟨M,T,hu,hy⟩ := hh ev
  have h1 := (cost_long hu hw hy hg ha hv hd).trans (hb ev)
  have h2 := wide_signed_gate (ht ev) hc.1 hw r hf hd
  have h3 := wide_signed_peak (ht ev) hc.1 a b r hf hd
  have h4 := wide_test_omit hn hL hc.1 hw r hf hd
  have h5 := tail_log (A:=A+1) hL hn' ev hC.le hp
  have h6 := test_square_price (A:=A+1) hL hn' ev hp hr.2.2
  have h7 := logUnit_absorb he (zero_lt_one.trans_le hL) hε hn' ev A
  exact (three_errors h1 h2 h3 h4).trans (by linarith only [h5,h6,h7])


lemma valid_long (n a b D E K : ℕ) :
    Sweep.variation (longGrid D E K) n (tunedSet n a b) (signedValue n) =
      Sweep.variation ((longGrid D E K).filter (goodIndex (tunedCut n)))
        n (tunedSet n a b) (signedValue n) := by
  rw [Sweep.variation,Sweep.variation,sum_filter]
  refine sum_congr rfl fun v hv => ?_
  by_cases he : goodIndex (tunedCut n) v
  · rw [ite_eq_left he]
  have hp := (mem_Icc.mp (mem_filter.mp (mem_product.mp hv).1).1).1
  have hx := (mem_filter.mp (mem_product.mp hv).2).2.2.one_lt
  have hu : v ∈ family (v.1*v.2) := family_iff.mpr
    ⟨hx.trans_le (Nat.le_mul_of_pos_left _ hp),le_rfl⟩
  rw [ite_eq_right he,sum_eq_zero (fun p ht => by rw [no_flag hu he ht,zero_mul]),abs_zero]

theorem long_variation (g : Global) (k A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D E, LongBox n D E (cut n k) →
    ∀ a b, Piece n a b →
      Sweep.variation (longGrid D E (cut n k)) n (tunedSet n a b) (signedValue n) ≤
        ε * logUnit n A := by
  filter_upwards [long_test g k A he,test_exists k A] with n hh hv ev D E hg a b hw
  rw [valid_long]
  exact by_tests fun w hd => hh ev _ _ hv D E hg a b hw _ w (filter_subset ..)
    (fun _ ht => (mem_filter.mp ht).2) hd

#print axioms economy_ready
#print axioms long_test
#print axioms valid_long
#print axioms long_variation

end ZwsAudit.PrimeMark
end
