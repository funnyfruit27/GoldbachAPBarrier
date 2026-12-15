import ZwsCheckPrimeMarkEdgeTriple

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

def tripleSum (n D X Y : ℕ) := measureX n (start n) (stop n) (threeTerms n D X Y)

lemma triple_compare (hq : 1 ≤ standard n) (hd : 1 ≤ D) (hx : 1 ≤ X) (hy : 1 ≤ Y)
    (ht : ∀ i j k, broadBound n (boxProbe n D (X*Y) (tripleCoeff n X Y i j k)) C)
    (hh : |errorAt n (start n) (stop n) -
      ∑ p ∈ twinSet n, signedValue n p| ≤ C) :
    |errorAt n (start n) (stop n) - tripleSum n D X Y| ≤ 17*C := by
  have he (i j k : Bool) : broadBound n (tripleSmall n D X Y i j k) (2*C) :=
    (ht i j k).powers (partPow i) (partPow j + partPow k)
  have hv := bool_bound (fun i => bool_bound (fun j => bool_bound (he i j)))
  have h1 := hv _ _ (full n)
  simp only [tripleSum,measureX,expand_triple hq hd hx hy,sum_add_distrib]
  unfold twinSet at hh
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h1,abs_le.mp hh]

theorem triple_rate (g : Global) (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ X ∈ Icc 1 (powerAt n α),
    ∀ Y ∈ Icc 1 (8 * standard n),
    |errorAt n (start n) (stop n) - tripleSum n D X Y| ≤ ε * logUnit n A := by
  obtain ⟨β,hb,hr⟩ := product_window ha
  have hh : 0 < ε/17 := by positivity
  filter_upwards [weighted_probe g ha hb A 12 0 2 hh,uniform_clean g A hh,
    test_exists 1 A,edge_available,eventually_ge_atTop 4096,hr]
    with n ht hs hv hc hn hr ev D hd X hx Y hy
  obtain ⟨hq,h1⟩ := standard_upper hn
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
  obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
  obtain ⟨hy1,hy2⟩ := mem_Icc.mp hy
  have h2 (d : ℕ) (h : d ≤ powerAt n α) :=
    (edge_limit (by omega : 1 ≤ n) ha.le h).trans (by omega : standard n ≤ n)
  have hm := ht ev D (X*Y) hd2 ((Nat.mul_le_mul hx2 hy2).trans hr)
  refine (triple_compare h1 hd1 hx1 hy1
    (fun i j k => hm _ (triple_prices hc (h2 D hd2) (h2 X hx2) (hy2.trans hq) i j k))
    (hs ev _ _ hv.1 _ _ (full n))).trans_eq ?_
  ring

#print axioms triple_compare
#print axioms triple_rate

end ZwsAudit.PrimeMark
end
