import ZwsCheckPrimeMarkFan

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

lemma opportunity_precision (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      |opportunity n (start n) (stop n) - 1/4 * capacityAt n| ≤ ε * capacityAt n := by
  filter_upwards [full_size he,eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/ε))]
    with n ha hn h ev
  refine abs_le.mpr ⟨by linarith only [ha ev],?_⟩
  have h1 : 4 * Tune.length (start n) (stop n) ≤ (n:ℝ) + 4 := by
    rw [Tune.length,Nat.card_Ioc]
    exact_mod_cast (show 4 * (stop n - start n) ≤ n + 4 by unfold Coupled.stop Coupled.start; omega)
  have h2 := (div_le_iff₀ he).mp h
  have h3 : Tune.length (start n) (stop n) ≤ (1/4+ε)*(n:ℝ) := by linarith only [h1,h2]
  rw [opportunity,capacityAt,mul_comm (sigma n)]
  linarith only [mul_le_mul_of_nonneg_right h3 (zero_le_one.trans (sigma_ge hn ev))]

theorem outside_law (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      ∀ u : ℕ, u ≤ 15*l →
      |(-outside n l j u) - (lineAt u*capacityAt n - n*centralMass n)| ≤ ε*capacityAt n := by
  have hd : 0 < ε/3 := by positivity
  filter_upwards [fan_law g hd,self_transfer g hd] with l h1 h2
  filter_upwards [h2,eventually_ge_atTop 6] with j h3 hj
  filter_upwards [h1 j hj,h3,opportunity_precision hd] with n ha hb hc ev u hu
  unfold lineAt
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (ha ev u hu),abs_le.mp (hb ev),abs_le.mp (hc ev),
    cut_split n l j u]

theorem outside_cap (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      ∀ u : ℕ, u ≤ 15*l →
        -outside n l j u ≤ (lineAt u + ε)*capacityAt n ∧
        (centralMass n ≤ ZwsAudit.threshold n →
          (lineAt u - ε)*capacityAt n ≤ -outside n l j u) := by
  have hd : 0 < ε/2 := by positivity
  filter_upwards [outside_law g hd] with l hl
  filter_upwards [hl] with j hj
  filter_upwards [hj,mass_decays hd,eventually_ge_atTop 2] with n ha hm hn ev u hu
  have ht := abs_le.mp (ha ev u hu)
  have hp : 0 ≤ n * centralMass n := by
    rw [← total_pair (by omega : 1 ≤ n),half_character]
    exact sum_nonneg fun _ _ => pair_nn ..
  have hv := capacity_nonneg hn ev
  refine ⟨by linarith only [ht.2,hp,mul_nonneg he.le hv],fun hh => ?_⟩
  have hx := (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n (α:=ℝ))).trans (hm ev).le
  linarith only [ht.1,hx]

#print axioms opportunity_precision
#print axioms outside_law
#print axioms outside_cap

end ZwsAudit.PrimeMark
end
