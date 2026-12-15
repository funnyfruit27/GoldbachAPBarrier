import ZwsCheckPrimeMarkSharpTrack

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

def MeshSuccess (n s : ℕ) : Prop :=
  (∀ a b : ℕ, Piece n a b →
      (s:ℝ)*|exactPairs n a b - opportunity n a b| ≤ 10*capacityAt n) ∧
    (s:ℝ)*|centerDeficit n| ≤ 11*capacityAt n

lemma mesh_derive (hn : 2 ≤ n) (ev : Even n) (hs : s ≤ n)
    (ht : ∀ t : ℕ, start n ≤ t → t ≤ stop n →
      (s:ℝ)*|sharpCum n t - sharpCum n u| ≤ 5*capacityAt n) :
    MeshSuccess n s := by
  have h (a b : ℕ) (hab : Piece n a b) :
      (s:ℝ)*|exactPairs n a b - opportunity n a b| ≤ 10*capacityAt n := by
    have h1 := ht a hab.left (hab.sorted.trans hab.right)
    have h2 := ht b (hab.left.trans hab.sorted) hab.right
    rw [half_character]
    change (s:ℝ)*|sharpMass n a b - opportunity n a b| ≤ _
    rw [← sharp_split n hab.sorted]
    rw [← abs_of_nonneg (Nat.cast_nonneg s : (0:ℝ) ≤ s),← abs_mul,abs_le] at h1 h2 ⊢
    constructor <;> linarith only [h1,h2]
  refine ⟨h,?_⟩
  have hu := h _ _ (full n)
  rw [total_pair (by omega)] at hu
  have hi := mul_le_mul_of_nonneg_left (endpoint_error hn ev) (Nat.cast_nonneg s)
  have hk : (s:ℝ)*sigma n ≤ capacityAt n := by
    rw [capacityAt,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (zero_le_one.trans (sigma_ge hn ev))
  have hw := hi.trans hk
  rw [centerDeficit]
  rw [← abs_of_nonneg (Nat.cast_nonneg s : (0:ℝ) ≤ s),← abs_mul,abs_le] at hu hw ⊢
  constructor <;> linarith only [hu,hw]

theorem mesh_all (g : Global) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ s : ℕ, 100 ≤ s →
      (s:ℝ) ≤ (X:ℝ)^(1/8:ℝ) → ∃ U : Finset ℕ, U ⊆ Windows.block X ∧
        (U.card:ℝ) ≤ K*SparseMid.rate X*(s:ℝ)^5 ∧
        ∀ n : ℕ, X ≤ n → n ≤ 2*X → Even n → n ∉ U → MeshSuccess n s := by
  obtain ⟨K,_,h⟩ := sharp_eventually g
  refine ⟨meshCost K+1,by unfold meshCost; positivity,?_⟩
  filter_upwards [h,mesh_trace g,eventually_ge_atTop 2] with X hX hv hx
  intro s hs hr
  have u := hX s (by exact_mod_cast (show 1 ≤ s by omega)) hr
  refine ⟨meshBad X s,mesh_subset X s,(mesh_card u (by omega)).trans ?_,?_⟩
  · have h0 : 0 ≤ SparseMid.rate X := by unfold SparseMid.rate; positivity
    gcongr
    linarith
  intro n hn hu ev ho
  exact mesh_derive (hx.trans hn) ev ((mesh_index (by omega) hr).trans hn)
    (hv s hs hr n hn hu ev ho)

#print axioms mesh_derive
#print axioms mesh_all

end ZwsAudit.PrimeMark
end
