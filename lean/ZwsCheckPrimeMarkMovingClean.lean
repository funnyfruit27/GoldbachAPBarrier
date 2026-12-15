import ZwsCheckPrimeMarkMovingScale
import ZwsCheckPrimeMarkMovingPrice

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

def coreSum (n y h a b : ℕ) := Twins.total n (cleanCore n y h a b)

theorem uniform_clean (g : Global) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ y h, rangeChoice n y h A →
    ∀ a b, Piece n a b →
      |errorAt n a b - coreSum n y h a b| ≤ ε * logUnit n A := by
  obtain ⟨C,hC,hh⟩ := free_cut g (A+1)
  filter_upwards [hh,eventually_ge_atTop 4096,dyad_grows.eventually (eventually_ge_atTop 1),
    logNatTop.eventually (eventually_ge_atTop 1),
    logNatTop.eventually (eventually_ge_atTop ((1+3*C+2*factorFee)/ε))]
    with n ha hn hs hL hε ev y h hr a b hw
  have hn' : 2 ≤ n := by omega
  obtain ⟨ht,hh'⟩ := ha ev
  obtain ⟨hc,hy,hp⟩ := price_fit hr hL hs
  have h1 := hh' y h hc a b hw
  rw [chosen_form hw] at h1
  have h2 := peak_omit ht hc.1 a b h
  have h3 := square_omit hn hL (by have := hc.1;omega : 1 ≤ y) hy hw h
  have h4 := pay_log hn' ev (A+1)
  have h5 := tail_log (A:=A+1) hL hn' ev hC.le hp
  have h6 := square_log (A:=A+1) hL hn' ev hp hr.2.2.1
  have h7 := logUnit_absorb he (zero_lt_one.trans_le hL) hε hn' ev A
  unfold coreSum
  refine (abs_sub_le _ (Twins.total n (chosen n y a b)) _).trans ?_
  refine (add_le_add h1 ((abs_sub_le ..).trans (add_le_add h2 h3))).trans ?_
  linarith only [h4,h5,h6,h7]

def sweepDepth (n : ℕ) := dyad n ^ 2
def sweepTop (n : ℕ) := ceilingCut n (sweepDepth n)
def sweepBottom (n : ℕ) := 2^(4*sweepDepth n)

lemma moving_exists (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, sweepBottom n ≤ sweepTop n ∧
      ∀ y ∈ Icc (sweepBottom n) (sweepTop n), rangeChoice n y (sweepDepth n) A := by
  filter_upwards [dyad_grows.eventually (eventually_ge_atTop (A+1027)),
    eventually_ge_atTop 1,logNatTop.eventually (eventually_ge_atTop 1)]
    with n hs hn hl
  refine ⟨growing_band hn hl (by omega : 100 ≤ dyad n) le_rfl,?_⟩
  intro y hy
  refine ⟨?_,le_rfl,mem_Icc.mp hy⟩
  rw [sweepDepth,sq]
  exact Nat.mul_le_mul_right _ hs

def sweepValue (n a b : ℕ) := coreSum n (sweepTop n) (sweepDepth n) a b

theorem classical_rate (g : Global) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
      |exactPairs n a b - (opportunity n a b + sweepValue n a b)| ≤
        ε * logUnit n A := by
  filter_upwards [uniform_clean g A he,moving_exists A] with n ha hb ev a b hw
  rw [← sub_sub]
  exact ha ev _ _ (hb.2 _ (mem_Icc.mpr ⟨hb.1,le_rfl⟩)) a b hw

#print axioms uniform_clean
#print axioms moving_exists
#print axioms classical_rate

end ZwsAudit.PrimeMark
end
