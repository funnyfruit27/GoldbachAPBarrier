import ZwsCheckProductBoxMember

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.ProductBox
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def centres (y : ℕ) := Ioc (3*sizeAt y) (5*sizeAt y)
def rowPairs (y h : ℕ) :=
  (pool y ×ˢ pool y).filter fun z => z.1 + z.2 = 2*h

lemma corridor_at (hh : h ∈ centres y) : corridor y (2*h) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hh
  exact ⟨by omega,by omega⟩

lemma centre_of (hy : 10 ≤ y) (hp : p ∈ pool y) (hq : q ∈ pool y) :
    ∃ h ∈ centres y, p+q=2*h := by
  obtain ⟨hl,hu⟩ := pool_range hp
  obtain ⟨hx,hv⟩ := pool_range hq
  obtain ⟨h,he⟩ := (pool_odd hy hp).add_odd (pool_odd hy hq)
  exact ⟨h,mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩

lemma split_count (y h : ℕ) : (rowPairs y h).card ≤ (picked y (2*h)).card := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · rintro ⟨p,q⟩ hz
    obtain ⟨hw,he⟩ := mem_filter.mp hz
    obtain ⟨hp,hq⟩ := mem_product.mp hw
    change p+q=2*h at he
    exact mem_filter.mpr ⟨hp,show 2*h-p ∈ pool y by rwa [show 2*h-p=q by omega]⟩
  rintro ⟨p,q⟩ hx ⟨a,b⟩ ht he
  have h1 : p+q=2*h := (mem_filter.mp hx).2
  have h2 : a+b=2*h := (mem_filter.mp ht).2
  change p=a at he
  exact Prod.ext he (show q=b by omega)

theorem sum_count (hy : 10 ≤ y) :
    (pool y).card^2 ≤ ∑ h ∈ centres y, (picked y (2*h)).card := by
  refine le_trans ?_ (sum_le_sum (s:=centres y) (fun h _ => split_count y h))
  unfold rowPairs
  simp only [card_filter]
  rw [sum_comm]
  trans ∑ _z ∈ pool y ×ˢ pool y, (1:ℕ)
  · simp [sq]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨h,hh,he⟩ := centre_of hy (mem_product.mp hz).1 (mem_product.mp hz).2
  rw [sum_eq_single_of_mem h hh,ite_eq_left he]
  exact fun j _ hne => ite_eq_right (by omega)

#print axioms centre_of
#print axioms split_count
#print axioms sum_count

end ZwsAudit.ProductBox
end
