import ZwsCheckBoxMain

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Grid
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap ZwsAudit.Box
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {f g : Fin k → ℕ}

def boxes (n k : ℕ) := tuples (fun _ : Fin k => 1) (fun _ => n)
def orders (n k m : ℕ) := (boxes n k).filter (fun f => Box.val f = m)
def rank (m : ℕ) := m.primeFactorsList.length
def allPrime (f : Fin k → ℕ) := ∀ i, (f i).Prime

theorem permutes (h : allPrime f) :
    (List.ofFn f).Perm (Box.val f).primeFactorsList := by
  refine Nat.primeFactorsList_unique (by rw [List.prod_ofFn];rfl) ?_
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact h i

theorem rank_val (h : allPrime f) : rank (Box.val f) = k :=
  (permutes h).length_eq.symm.trans List.length_ofFn

theorem boxed (h : allPrime f) (hv : Box.val f ≤ n) : f ∈ boxes n k := by
  have hp : 0 < Box.val f := prod_pos fun i _ => (h i).pos
  exact in_tuples.mpr fun i => ⟨(h i).one_lt,(Nat.le_of_dvd hp
    (dvd_prod_of_mem _ (mem_univ i))).trans hv,h i⟩

theorem primed (h : f ∈ boxes n k) : allPrime f :=
  fun i => (in_tuples.mp h i).2.2

theorem permutes_of_order (h : f ∈ orders n k m) :
    (List.ofFn f).Perm m.primeFactorsList := by
  obtain ⟨h1,rfl⟩ := mem_filter.mp h
  exact permutes (primed h1)

theorem order_iff (hm : 0 < m) (hn : m ≤ n) :
    f ∈ orders n k m ↔ (List.ofFn f).Perm m.primeFactorsList := by
  refine ⟨permutes_of_order,fun h => ?_⟩
  have he : Box.val f = m := by
    have hx := h.prod_eq
    rwa [List.prod_ofFn,Nat.prod_primeFactorsList hm.ne'] at hx
  have hp : allPrime f := fun i => Nat.prime_of_mem_primeFactorsList
    (h.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩))
  exact mem_filter.mpr ⟨boxed hp (he.le.trans hn),he⟩

theorem catalogue (hm : 0 < m) (hn : m ≤ n) (hk : rank m = k) :
    (orders n k m).image List.ofFn = m.primeFactorsList.permutations.toFinset := by
  ext l
  rw [List.mem_toFinset,List.mem_permutations,mem_image]
  refine ⟨?_,fun h => ?_⟩
  · rintro ⟨f,hf,rfl⟩
    exact permutes_of_order hf
  have ha : l.length = k := h.length_eq.trans hk
  have hl : ∃ f : Fin k → ℕ, List.ofFn f = l :=
    ⟨_,(List.ofFn_congr ha l.get).symm.trans (List.ofFn_get l)⟩
  obtain ⟨f,rfl⟩ := hl
  exact ⟨f,(order_iff hm hn).mpr h,rfl⟩

theorem order_le (hm : 0 < m) (hn : m ≤ n) (hk : rank m = k) :
    (orders n k m).card ≤ k.factorial := by
  rw [← card_image_of_injective _ List.ofFn_injective,catalogue hm hn hk]
  exact (List.toFinset_card_le _).trans_eq ((List.length_permutations _).trans
    (congrArg Nat.factorial hk))

theorem order_exact (hm : 0 < m) (hn : m ≤ n) (hk : rank m = k) (hs : Squarefree m) :
    (orders n k m).card = k.factorial := by
  rw [← card_image_of_injective _ List.ofFn_injective,catalogue hm hn hk,
    List.toFinset_card_of_nodup (List.nodup_permutations _
      ((Nat.squarefree_iff_nodup_primeFactorsList hm.ne').mp hs)),List.length_permutations]
  exact congrArg Nat.factorial hk

#print axioms order_exact
#print axioms order_le

end ZwsAudit.Grid
end
