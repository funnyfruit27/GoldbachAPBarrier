import ZwsCheckMarkedExpand

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {f : ℕ → ℕ → ℝ}

structure Edges (n a b Q : ℕ) (L R₀ : ℝ) : Prop where
  positive : 1 ≤ Q
  inside : Q ≤ n
  center : |errorAt n a b - bothAt n a b Q 1 1| ≤ L
  left : ∀ e ∈ Icc 2 Q, |bothAt n a b Q e 1| ≤ L
  right : ∀ d ∈ Icc 2 Q, |bothAt n a b Q 1 d| ≤ L
  interior : ∀ e d, 1 < e → 1 < d → e*d ≤ Q → |bothAt n a b Q e d| ≤ R₀
  nonneg : 0 ≤ R₀

lemma central_entry (n a b : ℕ) (hq : 1 ≤ Q) :
    exactPairs n a b - predicted n a b Q (inclusion 1) =
      errorAt n a b - bothAt n a b Q 1 1 := by
  rw [predicted,← sub_sub,errorAt]
  have he (m : ℕ) : stencil Q (inclusion 1) m = 1 := by
    rw [stencil,sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hq⟩)]
    · simp [inclusion,divides]
    intro e _ hh
    simp [inclusion,hh]
  simp only [bothAt,restricted,arena,baseValue,filtered,he,divides,one_dvd,ite_true,one_mul]

theorem ready_edges (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ Q, permitted n Q → ∀ a b, Piece n a b →
      Edges n a b Q (Tune.loss n Q a b ε) ((n:ℝ)^ε * Q) := by
  filter_upwards [Marked.uniform g he, Rougher.uniform g he,
    eventually_ge_atTop 72, logNatTop.eventually (eventually_ge_atTop 8)]
    with n hh hr hn hl ev Q hq a b hw
  obtain ⟨hlf,hpp,hrr⟩ := hh ev Q hq a b hw
  have hv : 8*Q ≤ start n := by exact_mod_cast hq.2.trans ((full n).frame hn hl).root
  refine ⟨hq.1,by have := ((full n).frame hn hl).ab;omega,?_,hlf,?_,hpp,by positivity⟩
  · rw [← central_entry n a b hq.1]
    exact hr ev _ hq _ (inclusion_rules 1 Q) _ _ hw
  intro d hd
  exact (single_le_sum (f:=fun d => |bothAt n a b Q 1 d|)
    (fun _ _ => abs_nonneg _) hd).trans hrr

lemma Edges.nn (h : Edges n a b Q L T) : 0 ≤ L := (abs_nonneg _).trans h.center

lemma axis_fee (h : Edges n a b Q L T) {u : ℕ → ℝ}
    (hu : ∀ e ∈ Icc 2 (Nat.sqrt Q), |u e| ≤ tau e * L) :
    |∑ e ∈ Icc 2 (Nat.sqrt Q), u e| ≤ (Nat.sqrt Q:ℝ)*envelope n ^ 2 * L := by
  have hs : Icc 2 (Nat.sqrt Q) ⊆ Icc 1 (Nat.sqrt Q) := Icc_subset_Icc_left (by decide)
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum hu).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => tau_nn _)).trans (div_sum (h.positive.trans h.inside)
      ((root_le Q).trans h.inside))) h.nn

#print axioms central_entry
#print axioms ready_edges
#print axioms axis_fee

end ZwsAudit.Marked
end
