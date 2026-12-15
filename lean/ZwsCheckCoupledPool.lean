import ZwsCheckCoupledUniform

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Coupled
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

abbrev Tiles := Finset (ℕ × ℕ)
def interior (w : ℕ × ℕ) := Ioc w.1 w.2
def lawful (n : ℕ) (F : Tiles) : Prop :=
  (∀ w ∈ F, Piece n w.1 w.2) ∧ (F : Set (ℕ × ℕ)).PairwiseDisjoint Coupled.interior

def positive (n : ℕ) (E : ℝ) (w : ℕ × ℕ) := max 0 (recoveryValue n w.1 w.2 - E)
def collect (n : ℕ) (E : ℝ) (F : Tiles) := ∑ w ∈ F, positive n E w

lemma pair_nn (n p : ℕ) : 0 ≤ pairValue n p := by
  have t (q : ℕ) : 0 ≤ ZwsAudit.theta q := by
    rw [ZwsAudit.theta]; split
    · exact log_nn _
    exact le_rfl
  exact mul_nonneg (t _) (t _)

theorem total_pair (hn : 1 ≤ n) :
    exactPairs n (start n) (stop n) = n * centralMass n := by
  rw [half_character,centralMass,central_eq hn]
  exact (mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)).symm

theorem joint_pairs (hn : 1 ≤ n) {F : Tiles} (h : lawful n F) :
    ∑ w ∈ F, exactPairs n w.1 w.2 ≤ n * centralMass n := by
  rw [← total_pair hn,half_character]
  simp_rw [half_character]
  have hx : F.biUnion Coupled.interior ⊆ Ioc (start n) (stop n) := by
    intro p hp
    obtain ⟨w,hw,hp⟩ := mem_biUnion.mp hp
    have hu := h.1 _ hw
    exact Ioc_subset_Ioc hu.left hu.right hp
  change (∑ w ∈ F, ∑ p ∈ Coupled.interior w, pairValue n p) ≤ _
  rw [← sum_biUnion h.2 (f:=pairValue n)]
  exact sum_le_sum_of_subset_of_nonneg hx (fun p _ _ => pair_nn _ _)

def Fits (n : ℕ) (E : ℝ) : Prop :=
  ∀ a b, Piece n a b → |exactPairs n a b - recoveryValue n a b| ≤ E

theorem pool (hn : 1 ≤ n) {E : ℝ} (h : Fits n E) (F : Tiles) (hf : lawful n F) :
    collect n E F ≤ n * centralMass n := by
  refine le_trans ?_ (joint_pairs hn hf)
  apply sum_le_sum
  intro w hw
  apply max_le
  · rw [half_character]
    exact sum_nonneg (fun p _ => pair_nn _ _)
  linarith only [(abs_le.mp (h _ _ (hf.1 w hw))).1]

theorem simultaneous (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ F : Tiles, lawful n F →
      collect n (asymPrice C n) F ≤ n * centralMass n := by
  obtain ⟨C,hC,h⟩ := compare_all g
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hv hn F hf
  exact pool hn hv F hf

#print axioms total_pair
#print axioms joint_pairs
#print axioms pool
#print axioms simultaneous

end ZwsAudit.Coupled
end
