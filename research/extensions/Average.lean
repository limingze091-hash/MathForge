import OrbitRows
noncomputable section
namespace FourCycle
open Real Finset
open scoped InnerProductSpace
variable {F H : Type} [RCLike F] [Fintype H] {d : ℕ}

omit [Fintype H] in
lemma norm_sum_cs {I : Type} [Fintype I] (f : I → F) :
    ‖∑ i,f i‖^2 ≤ (Fintype.card I:ℝ)*∑ i, ‖f i‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ f) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => ‖f i‖)

lemma press_energy [NeZero d] {w : MaskRows F H d} {a : ℝ} (hw : BalancedRows w a)
    (X : Tensor F d) :
    ∑ g : RowSpin d, power3 (press (shuffleRows w g) X) = mass d H a * ‖X‖^2 := by
  apply RCLike.ofReal_injective (K:=F)
  have h := press_parseval hw X X
  simp only [power3,RCLike.ofReal_sum,RCLike.ofReal_pow,RCLike.ofReal_mul]
  simp only [cross3,inner_self_eq_norm_sq_to_K] at h
  exact h

/-- Finite compression bound. There is no angle, energy or overlap assumption. -/
theorem row_bound [NeZero d] {w : MaskRows F H d} {a : ℝ} (hw : BalancedRows w a)
    (ha : 0 < a) (hh : 0 < Fintype.card H) (U V : Tensor F d) :
    (Fintype.card H:ℝ) * ‖⟪cycle F d,U+V⟫_F‖^2 ≤
    (((flatD V).rank:ℝ)+(Fintype.card H:ℝ)^2*(flatB U).rank)*(d:ℝ)^2*‖U+V‖^2 := by
  let f (g : RowSpin d) := cross3 (press (shuffleRows w g) (cycle F d))
    (press (shuffleRows w g) (U+V))
  let c : ℝ := ((flatD V).rank:ℝ)+(Fintype.card H:ℝ)^2*(flatB U).rank
  have hs : (∑ g, ‖f g‖^2) ≤ c*a*(mass d H a*‖U+V‖^2) := by
    rw [← press_energy hw, mul_sum]
    exact sum_le_sum fun g _ => compressed_bound (shuffle_balanced hw g) ha.le U V
  have hn := (norm_sum_cs f).trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
  have hp : 0 < (Fintype.card (Signs (d*d)):ℝ) := by exact_mod_cast Fintype.card_pos
  have hm : 0 < mass d H a := by unfold mass; positivity
  unfold f at hn
  rw [press_parseval hw,norm_mul,RCLike.norm_ofReal,abs_of_pos hm] at hn
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Signs (d*d)):ℝ)*a*mass d H a by positivity)
  apply le_trans _ (hn.trans _)
  · apply le_of_eq;unfold mass;ring
  · apply le_of_eq
    simp only [c,RowSpin,Vertex,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    ring
end FourCycle
end
#print axioms FourCycle.row_bound
