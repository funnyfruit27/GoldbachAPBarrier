import ZwsCheckPrimeMarkPolarCrt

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

theorem polar_congr (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ D E H F, polarRange n α D E → polarRange n α H F →
      |polarBill n D E H F - polarCRT n D E H F| ≤ ε * ((n:ℝ)/log n ^ A) := by
  obtain ⟨θ,ht,hv⟩ := volume_bound ha
  filter_upwards [polar_gate_rate A (half_pos he),volume_pay ht A (half_pos he),hv,edge_available,
    eventually_ge_atTop 4096,test_exists 1 0] with n h1 h2 h3 hc hn hs D E H F hd hh
  have hz : 1 ≤ tunedCut n := (Nat.one_le_pow _ _ (by decide : 1 ≤ 2)).trans hs.2.2
  have hm : powerAt n α ≤ 8*standard n :=
    (edge_limit (by omega : 1 ≤ n) ha.le le_rfl).trans (by omega)
  have hx := Icc_subset_Icc_right hm hd.1
  have hy := Icc_subset_Icc_right hm hh.1
  have he' := (mem_Icc.mp hd.2).2
  have hf' := (mem_Icc.mp hh.2).2
  have hh' := polar_count hn hz hc (mem_Icc.mp hx).2 (mem_Icc.mp hy).2 he' hf'
  have hv1 : ((polarBox n D E).card:ℝ) ≤ (n:ℝ)^θ := (Nat.cast_le.mpr (card_le_card
    (polar_sub he'))).trans (h3 D (mem_Icc.mp hd.1).2)
  have hv2 : ((polarBox n H F).card:ℝ) ≤ (n:ℝ)^θ := (Nat.cast_le.mpr (card_le_card
    (polar_sub hf'))).trans (h3 H (mem_Icc.mp hh.1).2)
  have ha' := mul_le_mul_of_nonneg_right hv2
    (by positivity : 0 ≤ 648 * log n ^ 18)
  have hw := hh'.trans ((mul_le_mul hv1 ha'
    (by positivity) (by positivity)).trans h2)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h1 D hx H hy E he' F hf'),abs_le.mp hw]

theorem polar_separated (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D E H F, polarRange n α D E → polarRange n α H F →
      |polarBill n D E H F - polarSep n D E H F| ≤ ε * ((n:ℝ)/log n ^ A) := by
  filter_upwards [polar_congr ha A (half_pos he),polar_split ha A (half_pos he)]
    with n ht hu ev D E H F hd hh
  exact (abs_sub_le _ (polarCRT n D E H F) _).trans ((add_le_add (ht D E H F hd hh)
    (hu ev D E H F hd hh)).trans_eq (by ring))

#print axioms polar_congr
#print axioms polar_separated

end ZwsAudit.PrimeMark
end
