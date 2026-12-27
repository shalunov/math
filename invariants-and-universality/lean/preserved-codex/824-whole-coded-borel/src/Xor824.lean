import XorPacking824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {z : M.obj} {P : M.obj → Prop}
include h

theorem xor_null (rz : real M z) (n : coinNull M P) :
    coinNull M (fun x => ∃ y, real M y ∧ xorAt M z M.omega x y ∧ P y) := by
  intro k nk
  obtain ⟨U,a,v⟩ := n k nk
  obtain ⟨V,b⟩ := xor_family h rz U
  refine ⟨V,xor_small h rz nk b a,?_⟩
  rintro x rx ⟨y,ry,e,p⟩
  exact xor_open h b rx e (v _ ry p)

/-- Simultaneous avoidance in the membership model. P need not have a Borel code. -/
theorem xor_avoid (ac : choice M) (rz : real M z) (n : coinNull M P) :
    ∃ x y, real M x ∧ real M y ∧
      (∀ i, nat M i → (M.app y i = M.one ↔ ¬ (M.app x i = M.one ↔ M.app z i = M.one))) ∧
      ¬ P x ∧ ¬ P y := by
  obtain ⟨U,a,b⟩ := null_union h ac n (xor_null h rz n) _ (one h).property
  obtain ⟨x,rx,c⟩ := half_avoided h a
  obtain ⟨y,ry,e⟩ := xor_real h rz rx
  exact ⟨x,y,rx,ry,e,fun u => c (b _ rx (.inl u)),fun v => c (b _ rx (.inr ⟨y,ry,e,v⟩))⟩
end Brief824.Degree
