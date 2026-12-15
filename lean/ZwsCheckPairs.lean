import ZwsCheckLabels
import ZwsCheckOverlap

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit.Nine
variable {N m p r q d : ℕ} {t x y : ℝ}

/-! The true-pair contribution is large in the aggregate without any
hypothesis. We delete equal primes to match the coprimality condition. -/
open SpectralChen.Sampling
variable {X i : ℕ}

def distinctBox (X : ℕ) := ((box (X:ℝ)) ×ˢ (box (X:ℝ))).filter (fun z => z.1 ≠ z.2)
def splitPairs (X i : ℕ) := (distinctBox X).filter (fun z => z.1+z.2=2*i)

theorem piece (_n : 8 ≤ X) (v : (p,q) ∈ distinctBox X) :
    ∃ i ∈ halves X, p+q=2*i := by
  have u := mem_product.mp (mem_filter.mp v).1
  obtain ⟨p₀,p₁,p₂⟩ := box_nat u.1
  obtain ⟨q₀,q₁,q₂⟩ := box_nat u.2
  obtain ⟨i,w⟩ := (p₀.odd_of_ne_two (by omega)).add_odd (q₀.odd_of_ne_two (by omega))
  exact ⟨i,mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩

theorem as_hit {z : ℕ × ℕ} (w : z ∈ splitPairs X i) : z.1 ∈ hits (2*i) := by
  rcases z with ⟨p,q⟩
  obtain ⟨c₀,t₁⟩ := mem_filter.mp w
  change p+q=2*i at t₁
  obtain ⟨u,v⟩ := mem_filter.mp c₀
  obtain ⟨p₀,p₁,p₂⟩ := box_nat (mem_product.mp u).1
  obtain ⟨q₀,q₁,q₂⟩ := box_nat (mem_product.mp u).2
  change p ≠ q at v
  have y : p.Coprime (2*i) := by
    rw [←t₁,Nat.coprime_comm,Nat.coprime_self_add_left]
    exact ((Nat.coprime_primes p₀ q₀).mpr v).symm
  change p ∈ hits (2*i)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_center.mpr
    ⟨by omega,by omega,by omega,y⟩,by omega,by omega⟩,p₀,?_⟩
  rwa [show 2*i-p=q by omega]

theorem split_card (X i : ℕ) : (splitPairs X i).card ≤ (hits (2*i)).card := by
  refine card_le_card_of_injOn Prod.fst (fun z h => as_hit h) ?_
  rintro ⟨p,q⟩ h ⟨a,b⟩ g e₁
  have u : p+q=2*i := (mem_filter.mp h).2
  have v : a+b=2*i := (mem_filter.mp g).2
  change p=a at e₁
  exact Prod.ext e₁ (show q=b by omega)

theorem total_box (n : 8 ≤ X) :
    (distinctBox X).card ≤ ∑ i ∈ halves X, (hits (2*i)).card := by
  refine le_trans ?_ (sum_le_sum (s:=halves X) (fun i _ => split_card X i))
  unfold splitPairs
  simp only [card_filter]
  rw [sum_comm]
  trans ∑ _z ∈ distinctBox X, (1:ℕ)
  · simp
  refine sum_le_sum fun z hz => ?_
  obtain ⟨i,hi,v⟩ := piece n (p:=z.1) (q:=z.2) hz
  rw [sum_eq_single_of_mem i hi,ite_eq_left v]
  exact fun j _ e₁ => ite_eq_right (by omega)

theorem deletion (X : ℕ) :
    (box X).card ^ 2 ≤ (distinctBox X).card + (box X).card := by
  let T := (box (X:ℝ)) ×ˢ (box (X:ℝ))
  have h : T ⊆ distinctBox X ∪ (box (X:ℝ)).image (fun n => (n,n)) := by
    rintro ⟨p,q⟩ hp
    by_cases v : p=q
    · subst q
      exact mem_union_right _ (mem_image.mpr ⟨p,(mem_product.mp hp).1,rfl⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,v⟩)
  have d := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  simpa only [T,card_product,sq] using d

theorem box_overflow : ∀ᶠ X : ℕ in atTop,
    357/100*(X:ℝ)^2 ≤ ((distinctBox X).card:ℝ)*Real.log X^2 := by
  have u : ∀ᶠ X : ℕ in atTop, 100 ≤ (box (X:ℝ)).card := by
    have v := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually supply
    have l : Tendsto (fun X : ℕ => Real.log X/(X:ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [v,l.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/100)),
          eventually_gt_atTop 1] with X p g n
    have y : 1 < (X:ℝ) := by exact_mod_cast n
    have j := (div_lt_iff₀ (by linarith : 0 < (X:ℝ))).mp g
    have k₀ : 19/10*(X:ℝ) ≤ (box X).card * Real.log X := p
    by_contra! f
    have h : ((box X).card:ℝ) < 100 := by exact_mod_cast f
    linarith only [mul_lt_mul_of_pos_right h (Real.log_pos y), j, y,k₀]
  filter_upwards [u,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually supply] with X w p
  have y : 19/10*(X:ℝ) ≤ (box X).card * Real.log X := p
  have z : ((box X).card:ℝ)^2 ≤ ((distinctBox X).card:ℝ) + (box X).card :=
    by exact_mod_cast deletion X
  have u₀ : 100 ≤ ((box X).card:ℝ) := by exact_mod_cast w
  have e₁ : 99/100*((box X).card:ℝ)^2 ≤ (distinctBox X).card := by
    linarith only [z,mul_le_mul_of_nonneg_left u₀ (Nat.cast_nonneg (α:=ℝ) (box X).card)]
  have e₂ := mul_le_mul_of_nonneg_right e₁ (sq_nonneg (Real.log X))
  linarith only [e₂,pow_le_pow_left₀ (by positivity) y 2,sq_nonneg (X:ℝ)]

#print axioms as_hit
#print axioms total_box
#print axioms box_overflow

end ZwsAudit.Nine
end
