import ZwsCheckMirrorMajor

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

def width (n m : ℕ) := n/(8*m)
def first (n m : ℕ) (i : Fin m) := n/2 + i.val * width n m
def last (n m : ℕ) (i : Fin m) := first n m i + width n m
def bin (n m : ℕ) (i : Fin m) := Ioc (first n m i) (last n m i)
def bar (n m : ℕ) (i : Fin m) (x : ℂ) (j : ℕ) : ℂ := if j ∈ bin n m i then x else 0
def packet (n m : ℕ) (z : Fin m → ℂ) (j : ℕ) := ∑ i, bar n m i (z i) j
def strength (m : ℕ) (z : Fin m → ℂ) := ∑ i, ‖z i‖^2
def points (n m : ℕ) (i : Fin m) := ∑ j ∈ bin n m i, coeff n j
def topEnd (n : ℕ) := 5*n/8

theorem width_pos (a : 1 ≤ m) (u : 16*m ≤ n) : 1 ≤ width n m :=
  (Nat.le_div_iff_mul_le (by omega : 0<8*m)).mpr (by omega)

theorem width_est (a : 1 ≤ m) (u : 16*m ≤ n) : n ≤ 16*m * width n m := by
  have v := width_pos a u
  have t : n < (width n m + 1) * (8*m) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0<8*m)).mp (Nat.lt_succ_self _)
  nlinarith

theorem bin_card (n m : ℕ) (i : Fin m) : (bin n m i).card = width n m := by
  rw [bin,Nat.card_Ioc,last,Nat.add_sub_cancel_left]

theorem last_add (n m : ℕ) (i : Fin m) :
    last n m i = n/2+(i.val+1)*width n m := by
  unfold last first
  ring

theorem bin_bounds {i : Fin m} (h : j ∈ bin n m i) : n/2 < j ∧ 8*j ≤ 5*n := by
  obtain ⟨a,b⟩ := mem_Ioc.mp h
  rw [first] at a
  rw [last_add] at b
  have w := Nat.mul_div_le n (8*m)
  have x : 8*(m*width n m) ≤ n := by rw [←mul_assoc];exact w
  have p := Nat.mul_le_mul_right (width n m) (show i.val+1 ≤ m from i.isLt)
  omega

theorem bin_band {i : Fin m} (h : j ∈ bin n m i) : 3*n ≤ 8*j ∧ 8*j ≤ 5*n := by
  have := bin_bounds h
  omega

theorem bin_sub (n m : ℕ) (i : Fin m) : bin n m i ⊆ row n := by
  intro j h
  have := bin_bounds h
  exact mem_Icc.mpr (by omega)

theorem bin_top (n m : ℕ) (i : Fin m) : bin n m i ⊆ segment n (topEnd n) := by
  intro j h
  have := bin_bounds h
  unfold topEnd
  exact mem_seg.mpr (by omega)

theorem bin_order {a b : Fin m} (h : a<b) : last n m a ≤ first n m b := by
  rw [last_add,first]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (show a.val+1 ≤ b.val from h)) _

theorem bin_unique {a b : Fin m} (ha : j ∈ bin n m a) (hb : j ∈ bin n m b) : a=b := by
  obtain ⟨u,v⟩ := mem_Ioc.mp ha
  obtain ⟨x,y⟩ := mem_Ioc.mp hb
  rcases lt_trichotomy a b with l|l|l
  · exact False.elim ((x.trans_le v).not_ge (bin_order l))
  · exact l
  · exact False.elim ((u.trans_le y).not_ge (bin_order l))

theorem packet_at {i : Fin m} (h : j ∈ bin n m i) (z : Fin m → ℂ) :
    packet n m z j = z i := by
  unfold packet
  rw [sum_eq_single i]
  · exact ite_eq_left h
  · intro b _ w
    exact ite_eq_right fun t => w (bin_unique t h)
  · simp

theorem packet_off (w : ∀ i, j ∉ bin n m i) (z : Fin m → ℂ) :
    packet n m z j = 0 :=
  sum_eq_zero fun i _ => ite_eq_right (w i)

theorem packet_support (n m : ℕ) (z : Fin m → ℂ) : band n (packet n m z) := by
  intro j _ h
  by_cases u : ∃ i, j ∈ bin n m i
  · obtain ⟨i,t⟩ := u;exact bin_band t
  · exact False.elim (h (packet_off (not_exists.mp u) z))

#print axioms width_est
#print axioms packet_at
#print axioms packet_support

end ZwsAudit.Mirror
end
