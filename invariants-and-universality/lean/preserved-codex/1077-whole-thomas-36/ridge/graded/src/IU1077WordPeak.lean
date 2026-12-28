import IU1077WordCuts
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Cancellation
noncomputable section
open Function Subgroup Set

open Presentation FreeGroup List

theorem common_bound {x y : F₂} {s : Word} (p : s <+: x.toWord) (q : s <+: y.toWord) :
    FreeGroup.norm (x⁻¹*y) + 2*s.length ≤ FreeGroup.norm x + FreeGroup.norm y := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨b,hb⟩ := q
  have k : x⁻¹*y = spell (invRev a ++ b) := by
    rw [spell_append]
    have z : x = spell s * spell a := by rw [← spell_append,ha]; exact mk_toWord.symm
    have w : y = spell s * spell b := by rw [← spell_append,hb]; exact mk_toWord.symm
    rw [z,w,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    rfl
  have t : FreeGroup.norm (x⁻¹*y) ≤ a.length + b.length := by
    rw [k,← invRev_length (L₁ := a),← length_append]
    exact norm_mk_le
  unfold FreeGroup.norm
  rw [← ha,← hb,length_append,length_append]
  unfold FreeGroup.norm at t
  omega

theorem edge_cut (x y : F₂) :
    ∃ s a b : Word, (x⁻¹).toWord = s++a ∧ y.toWord = s++b ∧
      (x*y).toWord = invRev a ++ b := by
  obtain ⟨s,a,b,ha,hb,r⟩ := common (x⁻¹).toWord y.toWord isReduced_toWord isReduced_toWord
  refine ⟨_,_,_,ha,hb,?_⟩
  rw [← inv_inv x,toWord_mul,toWord_inv,ha,hb,invRev_append]
  have eq : reduce (invRev a ++ invRev s ++ (s ++ b)) = reduce (invRev a ++ b) := by
    apply reduce.sound
    simp only [← mul_mk,← inv_mk,mul_assoc,inv_mul_cancel_left]
  rw [eq,r.reduce_eq]

def Head (x y : F₂) := ∃ a : Word, a <+: x.toWord ∧ a <+: y.toWord ∧
  FreeGroup.norm x < 2*a.length

/-- An edge longer than both incident steps leaves more than
half of the first reduced word uncancelled. -/
theorem head_step {x y v : F₂}
    (left : FreeGroup.norm x < FreeGroup.norm (x*y))
    (right : FreeGroup.norm y < FreeGroup.norm (x*y))
    (h : Head y v) : Head x (x*v) := by
  obtain ⟨s,a,b,ha,hb,k⟩ := edge_cut x v
  obtain ⟨c,p,q,l⟩ := h
  have sa : s <+: (x⁻¹).toWord := ⟨a,ha.symm⟩
  have sb : s <+: v.toWord := ⟨b,hb.symm⟩
  have sy : s <+: y.toWord := by
    rcases prefix_or_prefix_of_prefix sb q with t|t
    · exact t.trans p
    have u := common_bound (t.trans sa) p
    rw [inv_inv,norm_inv_eq] at u
    omega
  have u := common_bound sa sy
  rw [inv_inv,norm_inv_eq] at u
  have m : FreeGroup.norm x = s.length+a.length := by
    rw [← norm_inv_eq,FreeGroup.norm,ha,length_append]
  refine ⟨invRev a,⟨invRev s,?_⟩,⟨b,k.symm⟩,by rw [invRev_length]; omega⟩
  rw [← invRev_append,← ha,toWord_inv,invRev_invRev]

end
end IU1077.Graded.Cancellation
