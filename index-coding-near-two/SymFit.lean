module

public import Fit
public import FiniteFourier

/-! Geometric index coding: the incidence graph and equivariant fits. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Index
open Module Spectral
variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {d b : ℕ}

def act (K E : Type*) [Field K] [AddCommGroup E] [Module K E] (g : GroupOf F V) :
    (GroupOf F V → E) ≃ₗ[K] (GroupOf F V → E) where
  toFun v h := v (g.trans h)
  invFun v h := v (g.symm.trans h)
  left_inv v := by
    funext h
    change v (g.trans (g.symm.trans h)) = v h
    rw [show g.trans (g.symm.trans h) = h by ext x; simp]
  right_inv v := by
    funext h
    change v (g.symm.trans (g.trans h)) = v h
    rw [show g.symm.trans (g.trans h) = h by ext x; simp]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma act_trans (g h : GroupOf F V) :
    act K E (g.trans h) = (act K E g).trans (act K E h) := by
  ext x y
  rfl

def asMotion (K E : Type*) [Field K] [AddCommGroup E] [Module K E]
    {H : Type*} [AddCommGroup H] (U : Motion H F V) : Motion H K (GroupOf F V → E) where
  move A := act K E (U.move A)
  zero v := by
    funext g
    change v ((U.move 0).trans g) = v g
    rw [show (U.move 0).trans g = g by ext x; simp [U.zero]]
  add a b v := by
    have he : U.move (a+b) = (U.move b).trans (U.move a) := by ext;exact U.add _ _ _
    rw [he]
    rfl

namespace Fit
variable (u : Fit F V d K E b)

lemma carries (A : Frame F V) (g : GroupOf F V) {x : GroupOf F V → E}
    (hx : x ∈ u.space A) : act K E g x ∈ u.space (A.move g) := by
  intro h
  change x (g.trans h) ∈ u.localSpace ((A.move g).move h)
  rw [Frame.move_trans]
  exact hx _

variable [Fintype (GroupOf F V)]

lemma rank_lower {A : Frame F V} {i : Node F V d} (h : i.val.below A) :
    (Fintype.card (GroupOf F V) : ℝ) * b ≤ dim (u.space A) := by
  rw [← u.rank_block i]
  exact dim_mono (u.block_le h)

lemma small_move {A B : Frame F V} (g : GroupOf F V) (h : B.below A)
    (k : (B.move g).below A) :
    loss (u.space A) (act K E g).toLinearMap ≤ dim (u.space A) - dim (u.space B) := by
  unfold loss
  refine sub_le_sub le_rfl ?_
  apply dim_mono
  intro x hx
  exact ⟨u.space_mono h hx,u.space_mono k (u.carries B g hx)⟩

lemma large_move {A : Frame F V} {i : Node F V d} (h : i.val.below A)
    (g : GroupOf F V) (hc : A.cross (A.move g)) :
    (Fintype.card (GroupOf F V) : ℝ) * b ≤ loss (u.space A) (act K E g).toLinearMap := by
  rw [← u.rank_block i,← loss_symm]
  let T := keeps (u.space A) (act K E g).symm.toLinearMap
  have ht : T ≤ u.space (A.move g) := by
    intro x hx
    have hh := u.carries A g (x:=(act K E g).symm x) hx.2
    rwa [LinearEquiv.apply_symm_apply] at hh
  have he := dim_inc (u.block i) T
  rw [((u.block_disjoint h hc).mono_right ht).eq_bot,dim_bot] at he
  have hb := dim_mono (show u.block i ⊔ T ≤ u.space A from sup_le (u.block_le h) inf_le_left)
  change dim (u.block i) ≤ dim (u.space A) - dim T
  linarith

end Fit
end Index
