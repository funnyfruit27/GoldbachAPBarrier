import ZwsCheckGridOrder
import ZwsCheckGridGuard

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Grid
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap ZwsAudit.Box
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {f g z : Fin k → ℕ} {D₀ : ℝ}


def key (D₀ : ℝ) (f : Fin k → ℕ) := slot D₀ ∘ f
def lo (D₀ : ℝ) (z : Fin k → ℕ) (i : Fin k) := edge D₀ (z i-1)
def hi (D₀ : ℝ) (z : Fin k → ℕ) := edge D₀ ∘ z
def cell (D₀ : ℝ) (z : Fin k → ℕ) := tuples (lo D₀ z) (hi D₀ z)

def hist (D₀ : ℝ) (m : ℕ) := m.primeFactorsList.map (slot D₀)

theorem cell_iff (hd : 0 < D₀) :
    f ∈ cell D₀ z ↔ allPrime f ∧ key D₀ f = z := by
  rw [cell,in_tuples]
  constructor
  · intro h
    exact ⟨fun i => (h i).2.2,funext fun i =>
      (at_slot hd (h i).2.2.two_le).mp ⟨(h i).1,(h i).2.1⟩⟩
  rintro ⟨hp,rfl⟩ i
  have hh := (at_slot hd (hp i).two_le).mpr rfl
  exact ⟨hh.1,hh.2,hp i⟩

theorem cell_hist (hd : 0 < D₀) (hf : f ∈ cell D₀ z) (hg : g ∈ cell D₀ z) :
    (hist D₀ (Box.val f)).Perm (hist D₀ (Box.val g)) := by
  obtain ⟨hp,rfl⟩ := (cell_iff hd).mp hf
  obtain ⟨hq,he⟩ := (cell_iff hd).mp hg
  have ha := (permutes hp).map (slot D₀)
  have hb := (permutes hq).map (slot D₀)
  rw [List.map_ofFn] at ha
  rw [List.map_ofFn,show slot D₀ ∘ g = slot D₀ ∘ f from he] at hb
  exact ha.symm.trans hb

theorem length_bound (h : allPrime f) (he : Box.val f ≤ n) :
    (k:ℝ) ≤ 2*Real.log n := by
  have hx : Fits n f f :=
    ⟨fun i => (h i).two_le,fun _ => le_rfl,fun i => (in_tuples.mp (boxed h he) i).2.1,he⟩
  simpa only [Fintype.card_fin] using coarse_rank hx

theorem rank_bound (hm : 0 < m) (hn : m ≤ n) : (rank m:ℝ) ≤ 2*Real.log n := by
  let f := m.primeFactorsList.get
  have he : Box.val f = m := by
    rw [Box.val,← List.prod_ofFn,List.ofFn_get,Nat.prod_primeFactorsList hm.ne']
  exact length_bound (f:=f) (fun i => Nat.prime_of_mem_primeFactorsList
    (List.get_mem _ i)) (he.le.trans hn)

theorem growth (hd : 0 < D₀) (hp : allPrime f) :
    (Box.val (hi D₀ (key D₀ f)):ℝ) ≤ Real.exp ((k:ℝ)/D₀) * Box.val f := by
  rw [Box.val,Box.val,Nat.cast_prod,Nat.cast_prod]
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ =>
    edge_le hd (hp i).two_le)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul,mul_one_div]

#print axioms cell_hist
#print axioms rank_bound
#print axioms growth

end ZwsAudit.Grid
end
