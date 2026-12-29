import Disjoint
import Signs
noncomputable section
namespace FourCycle
open Real Finset
open scoped InnerProductSpace
variable {F H : Type} [RCLike F] [Fintype H] {d : ℕ}

abbrev MaskRows (F H : Type) (d : ℕ) := H → Vertex d → F
def press (w : MaskRows F H d) (X : Tensor F d) (i : H × Vertex d) (b c : Vertex d) : F :=
  ∑ v : Vertex d, w i.1 v * X ((v,c),(i.2,b))

structure BalancedRows (w : MaskRows F H d) (a : ℝ) : Prop where
  disj : ∀ h h' v, w h v ≠ 0 → w h' v ≠ 0 → h=h'
  single : ∀ h i i' j, w h (i,j) ≠ 0 → w h (i',j) ≠ 0 → i=i'
  row : ∀ h, ∑ v, ‖w h v‖^2 = a
  col : ∀ i, (d:ℝ) * (∑ h, ∑ j, ‖w h (i,j)‖^2) = (Fintype.card H:ℝ)*a

omit [Fintype H] in
lemma press_entry (w : MaskRows F H d) (h : H) (k l p i j q : Fin d) :
    press w (cycle F d) (h,k,l) (p,i) (j,q) =
      if p=l ∧ q=k then w h (i,j) else 0 := by
  rw [press,Fintype.sum_prod_type]
  have hg (x y : Fin d) : cycle F d (((x,y),(j,q)),((k,l),(p,i))) =
      if y=j ∧ q=k ∧ l=p ∧ i=x then 1 else 0 := rfl
  by_cases h1 : p=l
  · subst p
    by_cases h2 : q=k
    · subst q
      simp only [hg, true_and, and_true, mul_ite, mul_one, mul_zero]
      simp [ite_and]
    · simp [hg,h2]
  · simp [hg,h1,Ne.symm h1]

omit [Fintype H] in
lemma press_nz {w : MaskRows F H d} {i : H × Vertex d} {b c : Vertex d}
    (h : press w (cycle F d) i b c ≠ 0) :
    b.1=i.2.2 ∧ c.2=i.2.1 ∧ w i.1 (b.2,c.1) ≠ 0 := by
  rcases i with ⟨z,k,l⟩
  rcases b with ⟨p,u⟩
  rcases c with ⟨j,q⟩
  simp only [press_entry] at h
  split at h
  · rename_i he;exact ⟨he.1,he.2,h⟩
  · exact False.elim (h rfl)

lemma press_row {w : MaskRows F H d} {a : ℝ} (hw : BalancedRows w a) :
    frame (press w (cycle F d)) a := by
  apply sparse_frame
  · intro i i' b c h h'
    obtain ⟨e,f,g⟩ := press_nz h
    obtain ⟨e',f',g'⟩ := press_nz h'
    exact Prod.ext (hw.disj _ _ _ g g') (Prod.ext (f.symm.trans f') (e.symm.trans e'))
  · rintro ⟨h,k,l⟩
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,press_entry,apply_ite norm,norm_zero,
      ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),ite_and]
    rw [sum_eq_single l]
    · simpa using (Fintype.sum_prod_type (fun v => ‖w h v‖^2)).symm.trans (hw.row h)
    · intro y _ hy;simp [hy]
    · simp

lemma press_col {w : MaskRows F H d} {a : ℝ} (hw : BalancedRows w a) :
    frame (rev3 (press w (cycle F d))) ((Fintype.card H:ℝ)*a) := by
  apply sparse_frame
  · intro b b' i c h h'
    obtain ⟨e,_,g⟩ := press_nz h
    obtain ⟨e',_,g'⟩ := press_nz h'
    exact Prod.ext (e.trans e'.symm) (hw.single _ _ _ _ g g')
  · rintro ⟨p,i⟩
    rw [Fintype.sum_prod_type,← hw.col i,mul_sum]
    apply sum_congr rfl
    intro h _
    rw [Fintype.sum_prod_type]
    simp only [rev3,Fintype.sum_prod_type,press_entry,apply_ite norm,norm_zero,
      ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),ite_and]
    have aux (k : Fin d) :
        (∑ l : Fin d, ∑ j, ∑ q : Fin d, if p=l then
          (if q=k then ‖w h (i,j)‖^2 else 0) else 0) = ∑ j, ‖w h (i,j)‖^2 := by
      rw [sum_eq_single p]
      · simp
      · intro y _ hy;simp [hy.symm]
      · simp
    simp only [aux,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- The B side contributes at most card(H) slices for each rank label.
The D side contributes just one. -/
theorem compressed_bound {w : MaskRows F H d} {a : ℝ} (hw : BalancedRows w a)
    (ha : 0 ≤ a) (U V : Tensor F d) :
    ‖cross3 (press w (cycle F d)) (press w (U+V))‖^2 ≤
    (((flatD V).rank:ℝ)+(Fintype.card H:ℝ)^2*(flatB U).rank)*a*power3 (press w (U+V)) := by
  classical
  obtain ⟨f,g,hu⟩ := rank_expansion (flatB U)
  obtain ⟨p,q,hv⟩ := rank_expansion (flatD V)
  let v (k : Fin (flatD V).rank) := vec (fun i : H × Vertex d =>
    ∑ u, w i.1 u * p k (u,i.2))
  let z (l : H × Fin (flatB U).rank) := vec (fun b : Vertex d =>
    ∑ u, w l.1 u * f l.2 (u,b))
  let s (k : Fin (flatD V).rank) (b c : Vertex d) := q k (c,b)
  let t (l : H × Fin (flatB U).rank) (i : H × Vertex d) (c : Vertex d) :=
    if l.1 = i.1 then g l.2 (c,i.2) else 0
  have e (i : H × Vertex d) (b c : Vertex d) :
      press w (U+V) i b c = (∑ k, s k b c * v k i) + ∑ l, z l b * t l i c := by
    have h1 (u) : U ((u,c),(i.2,b)) = ∑ l, f l (u,b)*g l (c,i.2) := hu (u,b) (c,i.2)
    have h2 (u) : V ((u,c),(i.2,b)) = ∑ k, p k (u,i.2)*q k (c,b) := hv (u,i.2) (c,b)
    unfold press
    simp only [PiLp.add_apply,h1,h2,mul_add,sum_add_distrib,s,t,v,z,vec,PiLp.toLp_apply,
      Fintype.sum_prod_type (α₁:=H),mul_ite,mul_zero]
    rw [sum_eq_single_of_mem i.1 (mem_univ _) (fun x _ hx => by simp [hx])]
    simp only [if_true]
    rw [add_comm]
    congr 1
    · simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun k _ => sum_congr rfl (fun u _ => by ring))
    · simp only [mul_sum,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl (fun k _ => sum_congr rfl (fun u _ => by ring))
  apply (slice_split _ _ v z s t e ha (by positivity) (press_row hw) (press_col hw)).trans
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  exact le_of_eq (by ring)
end FourCycle
end
#print axioms FourCycle.compressed_bound
