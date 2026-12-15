import ZwsCheckPrimeMarkMovingLoss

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

def canPlace (n y h : ℕ) := 4 ≤ y ∧ y^(h+4) ≤ Nat.sqrt (standard n)

theorem free_cut (g : Global) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n → TailBound n C ∧
    ∀ y h : ℕ, canPlace n y h → ∀ a b, Piece n a b →
      |errorAt n a b - roughCell n y a b| ≤
        allowance n A + 2 * tailCost n h C := by
  obtain ⟨C,hC,hh⟩ := tail_uniform
  refine ⟨C,hC,?_⟩
  filter_upwards [ready_edges g (by norm_num : (0:ℝ) < 1/32),final_cost A,
    eventually_ge_atTop 4096,hh] with n hx hp hn ht ev
  refine ⟨ht ev,?_⟩
  intro y h hy a b hw
  have he := hx ev (standard n) (standard_scale hn).ok a b hw
  have ha := relative (gate_shallow hy.1 hy.2) he
  exact (abs_sub_le ..).trans (add_le_add (ha.trans (hp a b hw))
    (gate_replacement (ht ev) hy.1 hw h))

def chosen (n y a b : ℕ) := (arena n a b).filter (Twins.both n y)
def lowPeak (n y h a b : ℕ) := (chosen n y a b).filter fun p => peak n p ≤ h
def cleanCore (n y h a b : ℕ) := (lowPeak n y h a b).filter fun p =>
  Squarefree p ∧ Squarefree (n-p)

lemma to_four (hy : 4 ≤ y) (hp : Twins.both n y p) : Twins.both n 4 p :=
  ⟨hp.1,hp.2.1,fun q hq hd => hy.trans_lt (hp.2.2.1 q hq hd),
    fun q hq hd => hy.trans_lt (hp.2.2.2 q hq hd)⟩

lemma chosen_form (hw : Piece n a b) (y : ℕ) :
    roughCell n y a b = Twins.total n (chosen n y a b) := by
  rw [roughCell,Twins.total,chosen,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨ha,hb⟩ := mem_Ioo.mp (contained_all hw hp)
  split
  · rename_i hh;rw [pass_present hh,mul_one]
  rename_i hh;rw [pass_absent ha hb hh,mul_zero]

lemma peak_omit (hc : TailBound n C) (hy : 4 ≤ y) (a b h : ℕ) :
    |Twins.total n (chosen n y a b) - Twins.total n (lowPeak n y h a b)| ≤
      tailCost n h C := by
  let S := chosen n y a b \ lowPeak n y h a b
  have hh (p) (hp : p ∈ S) := to_four hy (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have ht (p) (hp : p ∈ S) : h ≤ peak n p := by
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hp
    exact (lt_of_not_ge (fun he => hb (mem_filter.mpr ⟨ha,he⟩))).le
  refine (shave (show lowPeak n y h a b ⊆ chosen n y a b from filter_subset ..) n).trans ?_
  refine le_trans (sum_le_sum fun p _ => ?_) (tail_sum hc hh ht)
  exact (le_mul_of_one_le_left (abs_nonneg _) (span_lower n p 4)).trans (outer_bound ..)

#print axioms free_cut
#print axioms to_four
#print axioms chosen_form
#print axioms peak_omit

end ZwsAudit.PrimeMark
end
