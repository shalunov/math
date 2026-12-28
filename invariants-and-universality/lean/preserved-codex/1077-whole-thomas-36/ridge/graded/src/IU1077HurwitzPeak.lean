import IU1077ConjugateArm
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Cancellation
noncomputable section
open Function Subgroup Set

open Presentation FreeGroup List

variable {m : ℕ} {x y : F₂} {u v : Word} {a b : Fin 2 × Bool}

theorem arm_clash (hx : Arm (2*m+1) x u a) (hy : Arm (2*m+1) y v b)
    (le : FreeGroup.norm y ≤ FreeGroup.norm x)
    (bad : FreeGroup.norm (x⁻¹*y) ≤ FreeGroup.norm x)
    (stable : FreeGroup.norm x ≤ FreeGroup.norm (y⁻¹*x*y)) :
    u = v ∧ a = b := by
  obtain ⟨s,c,d,hs,ht,e⟩ := edge_cut x⁻¹ y
  rw [inv_inv] at hs
  have lx := arm_length hx
  have ly := arm_length hy
  have l : v.length ≤ u.length := by omega
  have z : (v ++ replicate (m+1) b).length ≤ s.length := by
    unfold FreeGroup.norm at bad ly lx
    rw [e,hs,length_append,length_append,invRev_length] at bad
    rw [ht,length_append] at ly
    rw [length_append,length_replicate]
    omega
  have t : v ++ replicate (m+1) b <+: y.toWord := by
    rw [hy.2.2]
    exact start_block (by omega)
  have j := prefix_of_prefix_length_le t (show s <+: y.toWord from ⟨d,ht.symm⟩) z
  have q : s <+: u ++ replicate (2*m+1) a ++ invRev u := by
    rw [← hx.2.2]
    exact ⟨c,hs.symm⟩
  exact (arm_compare (by omega) l hx.2.1 (j.trans q)).resolve_left fun h =>
    stable.not_gt (compress hx hy h)

/-- At minimal total size, a short adjacent product forces exactly
equal arms and opposite signed central letters. -/
theorem minimal_pair (hx : Arm (2*m+1) x u a) (hy : Arm (2*m+1) y v b)
    (sx : FreeGroup.norm x ≤ FreeGroup.norm (y⁻¹*x*y))
    (sy : FreeGroup.norm y ≤ FreeGroup.norm (x*y*x⁻¹))
    (bad : ¬ (FreeGroup.norm x < FreeGroup.norm (x*y) ∧ FreeGroup.norm y < FreeGroup.norm (x*y))) :
    u = v ∧ a.1 = b.1 ∧ (!a.2) = b.2 := by
  rcases le_total (FreeGroup.norm y) (FreeGroup.norm x) with l|l
  · have h := arm_inverse hx
    have e : FreeGroup.norm (y⁻¹*x⁻¹*y) = FreeGroup.norm (y⁻¹*x*y) := by
      rw [← norm_inv_eq (x := y⁻¹*x*y),mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]
    obtain ⟨eq,ab⟩ := arm_clash h hy (by rw [norm_inv_eq]; exact l)
      (by rw [inv_inv,norm_inv_eq]; omega) (by rw [norm_inv_eq,e]; exact sx)
    exact ⟨eq,(Prod.mk.inj (show (a.1,!a.2) = (b.1,b.2) from ab)).1,congrArg Prod.snd ab⟩
  obtain ⟨eq,ab⟩ := arm_clash hy (arm_inverse hx) (by rw [norm_inv_eq]; exact l)
    (by rw [← mul_inv_rev,norm_inv_eq]; omega) (by rw [inv_inv]; exact sy)
  exact ⟨eq.symm,(Prod.mk.inj (show (a.1,!a.2) = (b.1,b.2) from ab.symm)).1,congrArg Prod.snd ab.symm⟩

end
end IU1077.Graded.Cancellation
