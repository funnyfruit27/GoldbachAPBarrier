import ZwsCheckPrimeMarkSharpMesh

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

def meshMask (X s j : ℕ) := sharpBad X (s:ℝ)
    (min (meshPin X) (meshNode X s j)) (max (meshPin X) (meshNode X s j))

def meshBad (X s : ℕ) := ((range (2*s+2)).biUnion (meshMask X s)) ∩ Windows.block X

def meshCost (K : ℝ) := 67108864*(SparseMid.size K)^2

lemma mesh_subset (X s : ℕ) : meshBad X s ⊆ Windows.block X := inter_subset_right

lemma mesh_card (h : SharpAt C s X) (hs : 1 ≤ s) :
    ((meshBad X s).card:ℝ) ≤ meshCost C * SparseMid.rate X * (s:ℝ)^5 := by
  have hu : ∀ j : ℕ, ((meshMask X s j).card:ℝ) ≤ 16777216*(SparseMid.size C)^2*SparseMid.rate X*(s:ℝ)^4 :=
    fun _ => mask_count h _ _
  have hl := h.p.log1
  have hc : (2*(s:ℝ)+2) ≤ 4*s := by exact_mod_cast (show 2*s+2 ≤ 4*s by omega)
  let R := 16777216*(SparseMid.size C)^2*SparseMid.rate X*(s:ℝ)^4
  have hr : 0 ≤ R := by unfold R SparseMid.rate; positivity
  calc
    _ ≤ (((range (2*s+2)).biUnion (meshMask X s)).card:ℝ) := by
      exact_mod_cast card_le_card (show meshBad X s ⊆ _ from inter_subset_left)
    _ ≤ (∑ j ∈ range (2*s+2), (meshMask X s j).card:ℕ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _j ∈ range (2*s+2), R := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun j _ => hu j
    _ = (2*(s:ℝ)+2)*R := by rw [sum_const,nsmul_eq_mul,card_range];push_cast;rfl
    _ ≤ 4*(s:ℝ)*R := mul_le_mul_of_nonneg_right hc hr
    _ = _ := by unfold R meshCost; ring

lemma mesh_outside (hn : X ≤ n) (hu : n ≤ 2*X) (ev : Even n) (ho : n ∉ meshBad X s)
    (hj : j < 2*s+2) : n ∉ meshMask X s j :=
  fun hm => ho (mem_inter.mpr ⟨mem_biUnion.mpr ⟨j,mem_range.mpr hj,hm⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,hu⟩,ev⟩⟩)

#print axioms mesh_subset
#print axioms mesh_card
#print axioms mesh_outside

end ZwsAudit.PrimeMark
end
