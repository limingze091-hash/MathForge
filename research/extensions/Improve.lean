import Threshold
noncomputable section
namespace FourCycle
open Real Finset
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d : ℕ} [NeZero d]

lemma spin_left_rank (s : Spins d) (U : Tensor F d) :
    (flatB (spin s U)).rank ≤ (flatB U).rank := by
  let f := Equiv.addRight (s.1.1,(rotate d s.1).2)
  let g := Equiv.addRight ((rotate d s.1).1,s.1.2)
  let a (i : Side d) := signAt F (s.2 0) i.1.2 * signAt F (s.2 3) i.1.1 *
    signAt F (s.2 2) i.2.1 * signAt F (s.2 3) i.2.2
  let b (j : Side d) := signAt F (s.2 0) j.1.1 * signAt F (s.2 1) j.1.2 *
    signAt F (s.2 2) j.2.2 * signAt F (s.2 1) j.2.1
  apply dRank _ _ f g a b
  intro i j
  change phase F s.2 (rotate d (i.1,j.2)) (j.1,i.2) * flatB U (f i) (g j) = _
  simp [phase,legVec,rotate,a,b,Fin.prod_univ_succ]
  left; ring

lemma spin_right_rank (s : Spins d) (V : Tensor F d) :
    (flatD (spin s V)).rank ≤ (flatD V).rank := by
  apply dRank _ _ (Equiv.addRight s.1) (Equiv.addRight (rotate d s.1))
    (fun i => ∏ l, signAt F (s.2 l) (legVec (rotate d i) l))
    (fun j => ∏ l, signAt F (s.2 l) (legVec j l))
  intro i j
  change phase F s.2 (rotate d i) j * flatD V (i+s.1) (j+rotate d s.1) = _
  rw [phase,prod_mul_distrib]; rfl

lemma spin_inner (s : Spins d) (Y : Tensor F d) :
    ⟪cycle F d,spin s Y⟫_F = ⟪cycle F d,Y⟫_F := by
  rw [diagonal_inner,diagonal_inner]
  apply Fintype.sum_equiv (Equiv.addRight s.1)
  intro i
  change phase F s.2 (rotate d i) (rotate d i) * flatD Y (i+s.1)
    (rotate d i + rotate d s.1) = _
  simp only [phase, sign_sq,prod_const_one,one_mul]
  rfl

lemma choose_spin (Y : Tensor F d) :
    ∃ s : Spins d, ‖cycle F d‖^2 * RCLike.re ⟪Y,spin s Y⟫_F ≤ ‖⟪cycle F d,Y⟫_F‖^2 := by
  have hh : ∑ s : Spins d, RCLike.re ⟪Y,spin s Y⟫_F =
      (Fintype.card (Flags d):ℝ) * ‖⟪cycle F d,Y⟫_F‖^2 := by
    change ∑ s : Spins d, RCLike.reLm ⟪Y,spin s Y⟫_F = _
    rw [← map_sum,← inner_sum,spin_sum,inner_smul_right,mul_assoc,
      ← inner_conj_symm (𝕜:=F) Y (cycle F d),RCLike.mul_conj]
    rw [← RCLike.ofReal_natCast,← RCLike.ofReal_pow,← RCLike.ofReal_mul]
    exact RCLike.ofReal_re _
  have h : (∑ s : Spins d, ‖cycle F d‖^2 * RCLike.re ⟪Y,spin s Y⟫_F) ≤
      ∑ _ : Spins d, ‖⟪cycle F d,Y⟫_F‖^2 := by
    rw [← mul_sum,hh,sum_const,card_univ,nsmul_eq_mul,target_norm_sq]
    simp only [Spins,Side,Vertex,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    exact le_of_eq (by ring)
  obtain ⟨s,_,h'⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨s,h'⟩

/-- One simultaneous signed translate reduces excess inverse squared
correlation by a factor of two, at most doubling each rank. -/
theorem improve (U V : Tensor F d) (hp : 0 < ‖⟪cycle F d,U+V⟫_F‖) :
    ∃ U' V' : Tensor F d, (flatB U').rank ≤ 2*(flatB U).rank ∧
      (flatD V').rank ≤ 2*(flatD V).rank ∧ 0 < ‖⟪cycle F d,U'+V'⟫_F‖ ∧
      2*ratioSq (U'+V') ≤ ratioSq (U+V)+1 := by
  let Y := U+V
  obtain ⟨s,hs⟩ := choose_spin Y
  have h : ‖⟪cycle F d,Y+spin s Y⟫_F‖ = 2*‖⟪cycle F d,Y⟫_F‖ := by
    rw [inner_add_right,spin_inner,← two_mul,norm_mul,RCLike.norm_two]
  refine ⟨U+spin s U,V+spin s V,?_,?_,?_⟩
  · rw [two_mul]
    exact (radd (flatB U) (flatB (spin s U))).trans (Nat.add_le_add_left (spin_left_rank s U) _)
  · rw [two_mul]
    exact (radd (flatD V) (flatD (spin s V))).trans (Nat.add_le_add_left (spin_right_rank s V) _)
  · rw [add_add_add_comm,← map_add]
    change 0 < ‖⟪cycle F d,Y+spin s Y⟫_F‖ ∧ 2*ratioSq (Y+spin s Y) ≤ ratioSq Y+1
    change 0 < ‖⟪cycle F d,Y⟫_F‖ at hp
    constructor
    · rw [h]; positivity
    · unfold ratioSq
      rw [h,mul_pow (‖cycle F d‖),norm_add_sq (𝕜:=F),spin_iso,mul_pow (‖cycle F d‖)]
      field_simp
      linarith only [hs]
end FourCycle
end
#print axioms FourCycle.improve
