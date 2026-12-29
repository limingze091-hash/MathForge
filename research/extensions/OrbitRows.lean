import Compress
noncomputable section
namespace FourCycle
open Real Finset
open scoped InnerProductSpace
variable {F H : Type} [RCLike F] [Fintype H] {d : ℕ}

abbrev RowSpin (d : ℕ) := Vertex d × Signs (d*d)
variable [NeZero d]
def shuffleRows (w : MaskRows F H d) (g : RowSpin d) : MaskRows F H d :=
  fun h v => signAt F g.2 (finProdFinEquiv v) * w h (v + g.1)

lemma shuffle_balanced {w : MaskRows F H d} {a : ℝ} (hw : BalancedRows w a) (g : RowSpin d) :
    BalancedRows (shuffleRows w g) a := by
  constructor
  · intro h h' v x y
    exact hw.disj _ _ _ (right_ne_zero_of_mul x) (right_ne_zero_of_mul y)
  · intro h i i' j x y
    exact add_right_cancel (hw.single h (i+g.1.1) (i'+g.1.1) (j+g.1.2)
      (right_ne_zero_of_mul x) (right_ne_zero_of_mul y))
  · intro h
    simp only [shuffleRows,norm_mul,norm_sign,one_mul]
    exact (Equiv.sum_comp (Equiv.addRight g.1) (fun v => ‖w h v‖^2)).trans (hw.row h)
  · intro i
    simp only [shuffleRows,norm_mul,norm_sign,one_mul]
    rw [← hw.col (i+g.1.1)]
    exact congrArg (fun z : ℝ => (d:ℝ)*z) (sum_congr rfl fun h _ =>
      Equiv.sum_comp (Equiv.addRight g.1.2) (fun j => ‖w h (i+g.1.1,j)‖^2))

omit [Fintype H] [NeZero d] in
lemma spin_vertex_pair (x y : Vertex d → F) :
    ∑ s : Signs (d*d), ⟪∑ v, signAt F s (finProdFinEquiv v) * x v,
      ∑ v, signAt F s (finProdFinEquiv v) * y v⟫_F =
       (Fintype.card (Signs (d*d)):F) * ∑ v, ⟪x v,y v⟫_F := by
  let e : Fin (d*d) ≃ Vertex d := finProdFinEquiv.symm
  have h (f : Vertex d → F) (s : Signs (d*d)) :
      ∑ v, signAt F s (finProdFinEquiv v)*f v = ∑ l, signAt F s l*f (e l) := by
    rw [← Equiv.sum_comp e]
    simp only [e,Equiv.apply_symm_apply]
  simp only [h]
  rw [signed_pair (fun l => x (e l)) (fun l => y (e l))]
  exact congrArg (fun z : F => (Fintype.card (Signs (d*d)):F)*z)
    (Equiv.sum_comp e (fun v => ⟪x v,y v⟫_F))

lemma pair_at {w : MaskRows F H d} {a : ℝ} (hw : BalancedRows w a)
    (X Y : Tensor F d) (h : H) (p b c : Vertex d) :
    ∑ g : RowSpin d, ⟪press (shuffleRows w g) X (h,p) b c,
                      press (shuffleRows w g) Y (h,p) b c⟫_F =
      (Fintype.card (Signs (d*d)):F) * (a:F) * ∑ v : Vertex d, ⟪X ((v,c),(p,b)),Y ((v,c),(p,b))⟫_F := by
  rw [Fintype.sum_prod_type]
  simp only [press,shuffleRows,mul_assoc,spin_vertex_pair,← mul_sum]
  rw [sum_comm]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  have he (z : Vertex d) : ⟪w h (v+z)*X ((v,c),(p,b)),w h (v+z)*Y ((v,c),(p,b))⟫_F =
      (‖w h (v+z)‖:F)^2*⟪X ((v,c),(p,b)),Y ((v,c),(p,b))⟫_F := by
    simp only [RCLike.inner_apply,map_mul,← RCLike.mul_conj]
    ring
  simp only [he,← sum_mul]
  have hh : (∑ z : Vertex d, (‖w h (v+z)‖:F)^2) = (a:F) := by
    rw [← hw.row h,RCLike.ofReal_sum]
    simp only [RCLike.ofReal_pow]
    exact Equiv.sum_comp (Equiv.addLeft v) (fun u => (‖w h u‖:F)^2)
  rw [hh]

def permPress (d : ℕ) : Index d ≃ Index d where
  toFun z := ((z.2.2,z.2.1),(z.1.1,z.1.2))
  invFun z := ((z.2.1,z.2.2),(z.1.2,z.1.1))
  left_inv := by intro; rfl
  right_inv := by intro; rfl

def mass (d : ℕ) (H : Type) [Fintype H] (a : ℝ) : ℝ :=
  (Fintype.card (Signs (d*d)):ℝ)*a*Fintype.card H

lemma press_parseval {w : MaskRows F H d} {a : ℝ} (hw : BalancedRows w a)
    (X Y : Tensor F d) :
    ∑ g : RowSpin d, cross3 (press (shuffleRows w g) X) (press (shuffleRows w g) Y) =
      (mass d H a : F) * ⟪X,Y⟫_F := by
  have hs (h : H) : (∑ p, ∑ b, ∑ c, ∑ g : RowSpin d,
      ⟪press (shuffleRows w g) X (h,p) b c,press (shuffleRows w g) Y (h,p) b c⟫_F) =
      (Fintype.card (Signs (d*d)):F)*(a:F)*⟪X,Y⟫_F := by
    simp only [pair_at hw,← mul_sum]
    rw [PiLp.inner_apply,← Equiv.sum_comp (permPress d)]
    simp only [Index,Side,Fintype.sum_prod_type (α₁:=Vertex d) (α₂:=Vertex d),
      Fintype.sum_prod_type (α₁:=Vertex d × Vertex d) (α₂:=Vertex d × Vertex d)]
    rfl
  unfold cross3
  rw [sum_comm,Fintype.sum_prod_type]
  have he (h : H) (p b : Vertex d) :
      (∑ g : RowSpin d, ∑ c, ⟪press (shuffleRows w g) X (h,p) b c,
      press (shuffleRows w g) Y (h,p) b c⟫_F) =
      ∑ c, ∑ g : RowSpin d, ⟪press (shuffleRows w g) X (h,p) b c,
      press (shuffleRows w g) Y (h,p) b c⟫_F := sum_comm
  rw [show (∑ h, ∑ p, ∑ g : RowSpin d, ∑ b, ∑ c,
      ⟪press (shuffleRows w g) X (h,p) b c,press (shuffleRows w g) Y (h,p) b c⟫_F) =
      ∑ h, (Fintype.card (Signs (d*d)):F)*(a:F)*⟪X,Y⟫_F from by
        apply sum_congr rfl;intro h _
        rw [← hs h]
        apply sum_congr rfl;intro p _
        rw [sum_comm];simp only [he]]
  simp only [sum_const,card_univ,nsmul_eq_mul,mass,RCLike.ofReal_mul,RCLike.ofReal_natCast]
  ring
end FourCycle
end
