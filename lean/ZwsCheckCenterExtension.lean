import ZwsCheckCenterSquare

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Center
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

open Shell (gap)


def extension (x : ℝ) := 12 * Cube.profile (gap*x-2*gap)

lemma extension_eq (hx : α ≤ 1) : extension α = cube α := by
  have h := Shell.gap_pos
  have hh := mul_le_mul_of_nonneg_left hx h.le
  rw [extension,first_piece (by linarith only [hh] : gap*α-2*gap+gap≤0),
    show gap*α-2*gap+gap+gap=gap*α by ring,show max 0 (gap*α)=gap*max 0 α by
      rw [mul_max_of_nonneg _ _ h.le,mul_zero],cube]
  field_simp

lemma scale_diff (l : List ℝ) (x : ℝ) :
    Wave.diff extension l x =
    12 * Wave.diff Cube.profile (l.map fun h => gap*h) (gap*x-2*gap) := by
  induction l generalizing x with
  | nil => rfl
  | cons h l ih =>
    rw [Wave.diff,ih,ih,List.map_cons,Wave.diff,show gap*(x-h)-2*gap=gap*x-2*gap-gap*h by ring,
      mul_sub]

lemma scale_prod (l : List ℝ) (h : ∀ x ∈ l, 0 ≤ x) :
    (l.map fun x => gap*x).prod ≤ l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := h x List.mem_cons_self
    have h2 : ∀ u ∈ l, 0 ≤ u := fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [List.map_cons,List.prod_cons,List.prod_cons]
    refine mul_le_mul (mul_le_of_le_one_left h1 (by norm_num [Shell.gap]))
      (ih h2) ?_ h1
    exact List.prod_nonneg (fun y hy => by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
      exact mul_nonneg Shell.gap_pos.le (h2 u hu))

def price := 12 * Cube.cubic
lemma price_pos : 0 < price := mul_pos (by norm_num) Cube.cubic_pos

theorem extension_regular : Cube.Regular extension price := by
  intro l hl hh x
  have h1 : ∀ y ∈ l.map (fun u => gap*u), 0 ≤ y := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    exact mul_nonneg Shell.gap_pos.le (hh u hu)
  rw [scale_diff,price,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<12),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact (Cube.profile_regular _ (by simpa using hl : (l.map (fun u => gap*u)).length ≤ 3)
    h1 _).trans (mul_le_mul_of_nonneg_left (scale_prod l hh) Cube.cubic_pos.le)

theorem master (hn : 2 ≤ n) (hm : 1 < m) (hx : coordinate n m.minFac ≤ T)
    (hz : Z ≤ 1) :
    |Hinge.mark n (peak Z) m| ≤ price * Cube.allowance n m T := by
  have he : Hinge.mark n (peak Z) m = Hinge.mark n (fun t => extension (Z-t)) m := by
    refine sum_congr rfl fun d _ => ?_
    simp only [peak,extension_eq (by linarith only [hz,Cube.x_nn n d] : Z-coordinate n d≤1)]
  rw [he]
  exact Cube.marked extension_regular price_pos.le hn hm hx Z

#print axioms extension_eq
#print axioms extension_regular
#print axioms master

end ZwsAudit.Center
end
