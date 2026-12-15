import ZwsCheckMomentDrift
import ZwsCheckMomentCost

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

open Finset Real PrimeSimplex ZwsAudit.Balance ZwsAudit.Sieve ZwsAudit.Hinge
open ZwsAudit.Slice
variable {K : ℝ × ℝ → ℝ} {u : Fin k → ℝ} {y : Fin (k+1) → ℕ} {η : ℝ} {d x : ℕ}

def bill (n : ℕ) (K : ℝ × ℝ → ℝ) (m : ℕ) :=
  max 0 (-mark m (fun t => K (coordinate n m,t)) m)

lemma tuple_exact (hx : 4 ≤ x) (hd : 0 < δ) (hp : primes y) (hm : num y ∈ layer x δ k)
    (n : ℕ) (K : ℝ × ℝ → ℝ) :
    coords (base y) (num y) ∈ simplex k 1 ∧
    bill n K (num y) = projected K k (coordinate n (num y),coords (base y) (num y)) := by
  have hs := plain_coords hx hd hp (Finset.mem_filter.mp hm).1
  have he : lift (coords (base y) (num y)) = coords y (num y) := lift_back hs.2.1
  refine ⟨inner_region (k:=k) hd ?_,?_⟩
  · change plain δ (lift _)
    rwa [he]
  have hc : coord 1 (coords (base y) (num y)) = coords y (num y) :=
    (coords_eq _).symm.trans he
  unfold projected hurt bill
  dsimp only
  rw [hc,mark_diff hp (layer_info hx hm).2.2.1]

lemma cover (hd : 0 < δ) (hK : Continuous K)
    (h1 : ∀ t ∈ Set.Icc (0:ℝ) 1, K (1,t) = f t) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, envelope n δ (bill n K) (lifted f η) := by
  have hh (k : ℕ) : ∀ᶠ n : ℕ in atTop, dominated (n/2) δ (bill n K) (lifted f η k) := by
    obtain ⟨ε,he,hf⟩ := drift hK h1 hη k
    filter_upwards [ratio_close he,eventually_ge_atTop 16] with n hn hx y hp hm
    obtain ⟨hs,hy⟩ := tuple_exact (by omega) hd hp hm n K
    have hi := Finset.mem_Ioc.mp (layer_info (by omega) hm).1
    have hj := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    have h := hn (num y) (num_pos hp) (by omega) (by omega)
    rw [hy]
    exact hf _ h.1 h.2 _ hs
  exact (eventually_all_finset _).mpr (fun k _ => hh k)

theorem one_sided_cap (g₀ : Global) (hp : primitivePair f p h)
    (hK : Continuous K) (h1 : ∀ t ∈ Set.Icc (0:ℝ) 1, K (1,t) = f t)
    (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → value n δ (bill n K) ≤ (cost f p + ε) * Zero.bench n := by
  obtain ⟨η,hη,hs⟩ := slack hp hd he
  have hc (k : ℕ) : Continuous (lifted f η k) :=
    (hurt_cont hp.continuous k).add continuous_const
  filter_upwards [cover hd hK h1 hη,central_cap g₀ hd hd' (G:=lifted f η)
    (fun k _ => hc k) (fun k _ u => add_nonneg (hurt_nonneg f k u) hη.le) hη,
    eventually_ge_atTop 72] with n hv hb hn ev
  exact (hb ev _ hv).trans (mul_le_mul_of_nonneg_right hs (bench_pos hn ev).le)

#print axioms tuple_exact
#print axioms cover
#print axioms one_sided_cap

end ZwsAudit.Moment
end
