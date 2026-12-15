import ZwsCheckPrimeMarkMovingCorner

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

lemma ray_cost (hn : 4096 ≤ n) (hw : Piece n a b) (hd : 1 ≤ D) (he : 1 ≤ E)
    (hp : D*E ≤ X) (hx : X ≤ ⌊(n:ℝ)^α⌋₊)
    (h0 : |errorAt n a b - ∑ p ∈ tunedSet n a b, signedValue n p| ≤ C)
    (hc : ∀ (l r : Bool) F, F ⊆ powerFamily n α → broadBound n (markedPart l r F n) C) :
    |errorAt n a b - raySum n a b D E X| ≤ 5*C := by
  have h1 := hc true false (focusBox D 1) (in_focus
    (((Nat.mul_le_mul_left D he).trans hp).trans hx)) a b hw
  have h2 := hc false true (focusBox 1 E) (in_focus
    (((Nat.mul_le_mul_right E hd).trans hp).trans hx)) a b hw
  have h3 := hc true true (focusBox D E) (in_focus (hp.trans hx)) a b hw
  have hv : corner D E X ⊆ powerFamily n α := by
    intro v hv
    obtain ⟨ht,hu⟩ := family_iff.mp (mem_filter.mp hv).1
    exact family_iff.mpr ⟨ht,hu.trans hx⟩
  have h4 := hc true true _ hv a b hw
  unfold raySum
  rw [sum_congr rfl (fun _ h => ray_split hn hw h D E X)]
  simp only [sum_sub_distrib,sum_add_distrib]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h0,abs_le.mp h1,abs_le.mp h2,abs_le.mp h3,abs_le.mp h4]

theorem ray_rate (g : Global) (ha : α < 1/4) (A : ℕ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D E X : ℕ, 1 ≤ D → 1 ≤ E →
      D*E ≤ X → X ≤ ⌊(n:ℝ)^α⌋₊ → ∀ a b, Piece n a b →
      |errorAt n a b - raySum n a b D E X| ≤ ε * logUnit n A := by
  have hu : 0 < ε/5 := by positivity
  filter_upwards [atom_total_rate g ha A hu,uniform_clean g A hu,
    test_exists 1 A,eventually_ge_atTop 4096] with n hh ht hv hn ev D E X hd he hp hx a b hw
  exact (ray_cost hn hw hd he hp hx (ht ev _ _ hv.1 a b hw) (hh ev)).trans_eq (by ring)

theorem ray_absolute (g : Global) (ha : α < 1/4) (A : ℕ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D E X : ℕ, 1 ≤ D → 1 ≤ E →
      D*E ≤ X → X ≤ ⌊(n:ℝ)^α⌋₊ → ∀ a b, Piece n a b →
      |exactPairs n a b - (opportunity n a b + raySum n a b D E X)| ≤
        ε * ((n:ℝ) / log n ^ A) := by
  obtain ⟨c,hc,h⟩ := Deletion.sigma_bound
  filter_upwards [ray_rate g ha (A+1) (mul_pos hε hc),h,
    logNatTop.eventually (eventually_gt_atTop 0)] with n hv hb hL ev D E X hd he hp hx a b hw
  have hu : c*sigma n ≤ log n := (hb ev).trans (Real.log_le_self hL.le)
  rw [← sub_sub]
  refine (hv ev D E X hd he hp hx a b hw).trans ?_
  rw [logUnit,pow_succ,capacityAt,div_mul_eq_div_div,← mul_div_assoc,div_le_iff₀ hL,
    ← mul_div_assoc,← mul_div_assoc ε,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ε*n)]) (by positivity)

#print axioms ray_cost
#print axioms ray_rate
#print axioms ray_absolute

end ZwsAudit.PrimeMark
end
