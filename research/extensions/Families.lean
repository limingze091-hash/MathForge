import Average
noncomputable section
namespace FourCycle
open Real Finset
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d k : ℕ} [NeZero d]

def cyclicRows (F : Type) [RCLike F] (hk : k ≤ d) : MaskRows F (Fin k) d :=
  fun h v => if v.2=v.1+Fin.castLE hk h then 1 else 0

omit [NeZero d] in
theorem cyclic_balanced (F : Type) [RCLike F] (hk : k ≤ d) :
    BalancedRows (cyclicRows F hk) d := by
  constructor
  · intro h h' v x y
    simp [cyclicRows] at x y
    exact Fin.castLE_injective hk (add_left_cancel (x.symm.trans y))
  · intro h i i' j x y
    simp [cyclicRows] at x y
    exact add_right_cancel (x.symm.trans y)
  · intro h
    rw [Fintype.sum_prod_type]
    simp [cyclicRows,apply_ite norm,ite_pow]
  · intro i
    simp [cyclicRows,apply_ite norm,ite_pow,mul_comm]

def gridRows (F : Type) [RCLike F] (hk : k ≤ d) : MaskRows F (Fin k × Fin d) d :=
  fun h v => if v = (h.2, Fin.castLE hk h.1) then 1 else 0

omit [NeZero d] in
theorem grid_balanced (F : Type) [RCLike F] (hk : k ≤ d) :
    BalancedRows (gridRows F hk) 1 := by
  constructor
  · intro h h' v x y
    simp [gridRows] at x y
    have e := Prod.mk.inj (x.symm.trans y)
    exact Prod.ext (Fin.castLE_injective hk e.2) e.1
  · intro h i i' j x y
    simp [gridRows] at x y
    exact x.1.trans y.1.symm
  · intro h
    simp [gridRows,apply_ite norm,ite_pow]
  · intro i
    rw [Fintype.sum_prod_type]
    simp [gridRows,ite_and,apply_ite norm,ite_pow,sum_ite_irrel,mul_comm]

def Budget (d : ℕ) (k : ℕ) : Prop :=
  ∃ j : ℕ, 0 < j ∧ j ≤ d ∧ (k = j ∨ k = j*d)

/-- A compression estimate uniform through arbitrarily large cancellation. -/
theorem finite_compression (hk : Budget d k) (U V : Tensor F d) :
    (k:ℝ)*‖⟪cycle F d,U+V⟫_F‖^2 ≤
    (((flatD V).rank:ℝ)+(k:ℝ)^2*(flatB U).rank)*(d:ℝ)^2*‖U+V‖^2 := by
  obtain ⟨j,hj,le,rfl|rfl⟩ := hk
  · simpa only [Fintype.card_fin] using
      row_bound (cyclic_balanced F le) (by exact_mod_cast NeZero.pos d) (by simpa using hj) U V
  · have hp : 0 < Fintype.card (Fin j × Fin d) := by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      exact Nat.mul_pos hj (NeZero.pos _)
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      row_bound (grid_balanced F le) one_pos hp U V

theorem rank_product (hk : Budget d k) (U V : Tensor F d)
    (hp : 0 < ‖⟪cycle F d,U+V⟫_F‖) :
    (k:ℝ)*(d:ℝ)^2 ≤ (((flatD V).rank:ℝ)+(k:ℝ)^2*(flatB U).rank)*ratioSq (U+V) := by
  have h := mul_le_mul_of_nonneg_right (finite_compression hk U V) (sq_nonneg (d:ℝ))
  rw [ratioSq,← mul_div_assoc,le_div_iff₀ (by positivity),mul_pow,target_norm_sq]
  linarith only [h]
end FourCycle
end
#print axioms FourCycle.finite_compression
#print axioms FourCycle.rank_product
