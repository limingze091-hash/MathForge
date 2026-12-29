import Descent
noncomputable section
namespace FourCycle
open Real
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d : ℕ} {a b c e : PlaneVec} {t : ℝ}

/-- Sufficient conditions for the original disk, without a price functional. -/
def Covered (U V : Tensor F d) : Prop :=
  d ≤ 2^87 ∨ (d:ℝ) ≤ (2*ratioSq (U+V))^87 ∨ 3/7 ≤ toll (U+V) ∨
  ((flatB U).rank:ℝ) ≤ (2*ratioSq (U+V))^70 ∨
  ((flatD V).rank:ℝ) ≤ (d:ℝ)^2*(2*ratioSq (U+V))^70 ∨
  ‖U‖^2+‖V‖^2 ≤ (2*ratioSq (U+V))^36*‖U+V‖^2 ∨
  -(1-1/2^36:ℝ)*‖U‖*‖V‖ ≤ ⟪U,V⟫_ℝ ∨
  rate d (flatB U).rank + rate d (flatD V).rank + 5*toll (U+V)^2/32 ≤ 4 ∨
  16*ratioSq (U+V)^2*(flatB U).rank*(flatD V).rank < 3*(d:ℝ)^4

theorem covers_disk (hd : 2 ≤ d) (U V : Tensor F d) (hu : U ≠ 0) (hv : V ≠ 0)
    (hne : U+V ≠ 0) (hp : 0 < ‖⟪cycle F d,U+V⟫_F‖) (h : Covered U V) :
    4 ≤ disk (rate d (flatB U).rank) (rate d (flatD V).rank) (toll (U+V)) := by
  by_contra! bad
  have f := disk_failure hd U V hu hne hp bad
  have p := disk_rank_window hd U V hu hv hne hp bad
  rcases h with h|h|h|h|h|h|h|h|h
  · exact f.dimension.not_ge h
  · exact f.overlap.not_ge h
  · exact f.gap.not_ge h
  · exact p.1.not_ge h
  · exact p.2.not_ge h
  · exact f.energy.not_ge h
  · exact f.angle.not_ge h
  · exact f.trade.not_ge h
  · exact h.not_ge f.product

theorem directional72_covered (hd : 2 ≤ d) (ha : unitDir a) (hb : unitDir b)
    (hc : unitDir c) (he : unitDir e) (ht : 0 < t)
    (U V : Tensor F d) (hne : U+V ≠ 0)
    (hB : hasGap d (flatB U).rank (length2D (b-e)) t)
    (hD : hasGap d (flatD V).rank (length2D (a+b+c+e)) t)
    (h : Covered U V ∨ 3/7 ≤ t) : target72 t U V := by
  by_contra bad
  have f := failure_is_extreme hd ha hb hc he ht U V hne hB hD bad
  have hp := positive_bad U V bad
  rcases h with h|h
  · have hr := wire_positive (wireB U) f.left_ne
    have hm := wire_positive (wireD V) f.right_ne
    have hs : toll (U+V) < t :=
      lt_of_not_ge (fun hh => bad ((target_iff_toll hd ht U V hp).mpr hh))
    have hu := disk_of_placement hd ha hb hc he ht hr hm hB hD
    exact (covers_disk hd U V f.left_ne f.right_ne hne hp h).not_gt
      ((disk_strict (rate_pos hd hr) (toll_nonneg _) hs).trans_le hu)
  · exact (failure_window hd ha hb hc he ht U V hne hB hD bad).1.not_ge h

theorem directional72_upto_pow87 (hd : 2 ≤ d) (limit : d ≤ 2^87)
    (ha : unitDir a) (hb : unitDir b) (hc : unitDir c) (he : unitDir e) (ht : 0 < t)
    (U V : Tensor F d) (hne : U+V ≠ 0)
    (hB : hasGap d (flatB U).rank (length2D (b-e)) t)
    (hD : hasGap d (flatD V).rank (length2D (a+b+c+e)) t) : target72 t U V :=
  directional72_covered hd ha hb hc he ht U V hne hB hD (Or.inl (Or.inl limit))

theorem directional72_rank70 (hd : 2 ≤ d)
    (ha : unitDir a) (hb : unitDir b) (hc : unitDir c) (he : unitDir e) (ht : 0 < t)
    (U V : Tensor F d) (hne : U+V ≠ 0)
    (hB : hasGap d (flatB U).rank (length2D (b-e)) t)
    (hD : hasGap d (flatD V).rank (length2D (a+b+c+e)) t)
    (cap : (flatB U).rank ≤ 2^70 ∨ (flatD V).rank ≤ d^2*2^70) : target72 t U V := by
  by_contra bad
  have hp := positive_bad U V bad
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (show 2 ≤ 2*ratioSq (U+V) by linarith only [ratio_one _ hp]) 70
  apply bad
  apply directional72_covered hd ha hb hc he ht U V hne hB hD
  refine Or.inl (Or.inr (Or.inr (Or.inr ?_)))
  rcases cap with h|h
  · exact Or.inl ((show ((flatB U).rank:ℝ) ≤ 2^70 by exact_mod_cast h).trans h2)
  · exact Or.inr (Or.inl ((show ((flatD V).rank:ℝ) ≤ (d:ℝ)^2*2^70 by exact_mod_cast h).trans
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))))

/-- The residual problem after compression and descent.
Its truth for all dimensions is left open in this file. -/
def HighOverlapCore (F : Type) [RCLike F] : Prop :=
  ∀ d : ℕ, 2^87 < d → ∀ U V : Tensor F d, U ≠ 0 → V ≠ 0 → U+V ≠ 0 →
    0 < ‖⟪cycle F d,U+V⟫_F‖ → ratioSq (U+V) < 13/12 →
    Remainder U V → (2*ratioSq (U+V))^70 < ((flatB U).rank:ℝ) →
    (d:ℝ)^2*(2*ratioSq (U+V))^70 < ((flatD V).rank:ℝ) →
    4 ≤ disk (rate d (flatB U).rank) (rate d (flatD V).rank) (toll (U+V))

theorem directional72_iff_high : Directional72 F ↔ HighOverlapCore F := by
  constructor
  · intro h d hd U V hu _ hne hp _ _ _ _
    exact disk_of_directional72 h (by omega) U V hu hne hp
  · intro h d hd a b c e ha hb hc he t ht U V hne hB hD
    change target72 t U V
    by_contra bad
    obtain ⟨s,X,Y,⟨hs,hne',h1,h2,fail⟩,high⟩ := high_overlap hd ha hb hc he U V
      (t:=t) ⟨ht,hne,hB,hD,bad⟩
    have f := failure_is_extreme hd ha hb hc he hs X Y hne' h1 h2 fail
    have hp := positive_bad X Y fail
    have hr := wire_positive (wireB X) f.left_ne
    have hm := wire_positive (wireD Y) f.right_ne
    have hw : toll (X+Y) < s :=
      lt_of_not_ge (fun hw => fail ((target_iff_toll hd hs X Y hp).mpr hw))
    have hc' := disk_of_placement hd ha hb hc he hs hr hm h1 h2
    have hin := (disk_strict (rate_pos hd hr) (toll_nonneg _) hw).trans_le hc'
    have r := disk_failure hd X Y f.left_ne hne' hp hin
    have p := disk_rank_window hd X Y f.left_ne f.right_ne hne' hp hin
    exact hin.not_ge (h d r.dimension X Y f.left_ne f.right_ne hne' hp high r p.1 p.2)

theorem circleCore_iff_high : CircleCore F ↔ HighOverlapCore F :=
  directional72_iff_core.symm.trans directional72_iff_high

/-- Scalar obstruction to continuing by optimizing only the compression parameter.
It says nothing about existence of tensors with these parameters. -/
theorem scalar_limits (D : ℝ) (hD : 1 ≤ D) :
    (∀ k : ℝ, k*D^2 ≤ D^((18:ℝ)/5)+k^2*D) ∧
    disk 1 (18/5) (1/20) < 4 := by
  constructor
  · intro k
    have e : D^3 ≤ D^((18:ℝ)/5) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
    linarith only [e,mul_nonneg (by linarith : 0 ≤ D) (sq_nonneg (k-D/2)),
      show 0 ≤ D^3 by positivity]
  · norm_num [disk,max_eq_right]

end FourCycle
end
#print FourCycle.Covered
#print FourCycle.HighOverlapCore
#check FourCycle.directional72_upto_pow87
#check FourCycle.directional72_rank70
#check FourCycle.circleCore_iff_high
#print axioms FourCycle.covers_disk
#print axioms FourCycle.directional72_covered
#print axioms FourCycle.directional72_upto_pow87
#print axioms FourCycle.directional72_rank70
#print axioms FourCycle.directional72_iff_high
#print axioms FourCycle.circleCore_iff_high
#print axioms FourCycle.scalar_limits
