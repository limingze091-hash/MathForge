import Families
noncomputable section
namespace FourCycle
open Real Finset
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d : ℕ}

lemma floor_within (d : ℕ) (z : ℝ) (hz : 1 ≤ z) (hl : z ≤ d) :
    ∃ j : ℕ, 0 < j ∧ j ≤ d ∧ (j:ℝ) ≤ z ∧ z ≤ 2*(j:ℝ) := by
  let j := ⌊z⌋₊
  have h : (j:ℝ) ≤ z := Nat.floor_le (by linarith)
  have h' : 1 ≤ j := Nat.le_floor (by simpa using hz)
  have h'' : 1 ≤ (j:ℝ) := by exact_mod_cast h'
  exact ⟨j,h',by exact_mod_cast h.trans hl,h,by linarith [show z < (j:ℝ)+1 from Nat.lt_floor_add_one z]⟩

lemma budget_within (hd : 0 < d) (z : ℝ) (hz : 1 ≤ z) (hl : z ≤ (d:ℝ)^2) :
    ∃ k : ℕ, Budget d k ∧ (k:ℝ) ≤ z ∧ z ≤ 2*(k:ℝ) := by
  by_cases he : z ≤ d
  · obtain ⟨j,hj,jd,a,b⟩ := floor_within d z hz he
    exact ⟨j,⟨j,hj,jd,Or.inl rfl⟩,a,b⟩
  have h : (0:ℝ) < d := by positivity
  obtain ⟨j,hj,jd,a,b⟩ := floor_within d (z/d)
    ((le_div_iff₀ h).mpr (by linarith)) ((div_le_iff₀ h).mpr (by linarith))
  refine ⟨j*d,⟨j,hj,jd,Or.inr rfl⟩,?_,?_⟩
  · rw [Nat.cast_mul]; exact (le_div_iff₀ h).mp a
  · rw [Nat.cast_mul,← mul_assoc]; exact (div_le_iff₀ h).mp b

lemma numeric_product {D R r m : ℝ} (hD : 0 < D) (hr : 0 < r) (hR : 0 < R)
    (k : ℝ) (hi : k ≤ D/(2*R*r)) (lo : D/(2*R*r) ≤ 2*k)
    (hb : k*D ≤ (m+k^2*r)*R) :
    3*D^2 ≤ 16*R^2*r*m := by
  have h : 0 < 2*R*r := by positivity
  have a := (le_div_iff₀ h).mp hi
  have b := (div_le_iff₀ h).mp lo
  have e : 0 ≤ (4*k*R*r-D)*(3*D-4*k*R*r) :=
    mul_nonneg (by linarith) (by linarith)
  linarith only [e,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 16*R*r)]

/-- Product obstruction, including complete freedom to cancel. -/
theorem compression_product (hd : 0 < d) (U V : Tensor F d) (hu : U ≠ 0)
    (hp : 0 < ‖⟪cycle F d,U+V⟫_F‖)
    (hsmall : 2*ratioSq (U+V)*(flatB U).rank ≤ (d:ℝ)^2) :
    3*(d:ℝ)^4 ≤ 16*ratioSq (U+V)^2*(flatB U).rank*(flatD V).rank := by
  haveI : NeZero d := ⟨hd.ne'⟩
  have hr : 1 ≤ ((flatB U).rank:ℝ) := by
    exact_mod_cast (show 1 ≤ (flatB U).rank from wire_positive (wireB U) hu)
  have hx := ratio_one (U+V) hp
  have h : 1 ≤ 2*ratioSq (U+V)*(flatB U).rank := by nlinarith
  have hh : 0 < 2*ratioSq (U+V)*(flatB U).rank := by linarith
  obtain ⟨k,hk,a,b⟩ := budget_within hd ((d:ℝ)^2/(2*ratioSq (U+V)*(flatB U).rank))
    (by rw [le_div_iff₀ hh,one_mul];exact hsmall) (div_le_self (sq_nonneg _) h)
  have hh' := numeric_product (by positivity) (lt_of_lt_of_le zero_lt_one hr)
    (lt_of_lt_of_le zero_lt_one hx) (k:ℝ) a b (rank_product hk U V hp)
  linarith only [hh']

end FourCycle
end
#print axioms FourCycle.compression_product
