import IU1077ArmCompare
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Cancellation
noncomputable section
open Function Subgroup Set

open Presentation FreeGroup List

def Arm (n : ℕ) (x : F₂) (u : Word) (a : Fin 2 × Bool) :=
  IsReduced u ∧ Clear u a.1 ∧ x.toWord = u ++ replicate n a ++ invRev u

variable {n : ℕ} {x y : F₂} {u v : Word} {a b : Fin 2 × Bool}

theorem arm_length (h : Arm n x u a) : FreeGroup.norm x = 2*u.length + n := by
  simp only [FreeGroup.norm,h.2.2,length_append,length_replicate,invRev_length]
  omega

theorem arm_inverse (h : Arm n x u a) : Arm n x⁻¹ u (a.1,!a.2) := by
  refine ⟨h.1,h.2.1,?_⟩
  rw [toWord_inv,h.2.2,invRev_append,invRev_append,inverse_block,invRev_invRev,append_assoc]

theorem compress {m : ℕ} (hx : Arm (2*m+1) x u a) (hy : Arm (2*m+1) y v b)
    (p : v ++ replicate (m+1) b <+: u) :
    FreeGroup.norm (y⁻¹*x*y) < FreeGroup.norm x := by
  have s : v ++ replicate (m+1) b <+: y.toWord := by
    rw [hy.2.2]; exact start_block (by omega)
  have r : (spell u).toWord = u := (toWord_mk.trans hx.1.reduce_eq)
  have l := common_bound s (show v ++ replicate (m+1) b <+: (spell u).toWord from r.symm ▸ p)
  have j : FreeGroup.norm (spell u) = u.length := congrArg List.length r
  rw [length_append,length_replicate,arm_length hy] at l
  have t : x = spell u * spell (replicate (2*m+1) a) * (spell u)⁻¹ := by
    have f : x = spell x.toWord := mk_toWord.symm
    rw [f,hx.2.2,spell_append,spell_append]
    rfl
  have e : y⁻¹*x*y =
      y⁻¹*spell u * spell (replicate (2*m+1) a) * (y⁻¹*spell u)⁻¹ := by rw [t]; group
  rw [e,arm_length hx]
  apply lt_of_le_of_lt (FreeGroup.norm_mul_le ..)
  rw [norm_inv_eq]
  have t₁ := FreeGroup.norm_mul_le (y⁻¹*spell u) (spell (replicate (2*m+1) a))
  have t₂ : FreeGroup.norm (spell (replicate (2*m+1) a)) ≤ 2*m+1 :=
    norm_mk_le.trans (length_replicate ..).le
  omega

end
end IU1077.Graded.Cancellation
