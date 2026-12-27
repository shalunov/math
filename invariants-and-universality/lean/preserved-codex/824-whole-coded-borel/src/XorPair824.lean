import Xor824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {z U V k : M.obj} {P : M.obj → Prop}
include h

/-- One family and its translate can be packed together at the next budget in
bare ZF. The actual translation injection replaces a comparison of cardinals. -/
theorem xor_pair_small (rz : real M z) (nk : nat M k) (v : xorFamily M z U V)
    (a : smallOpen M U (M.succ k)) : smallOpen M (cup M V U) k := by
  intro n nn
  obtain ⟨D,d,J,p⟩ := a n nn
  obtain ⟨A,e,f,m,i⟩ := xor_embedding h rz nn v d
  refine ⟨cup M A D,?_,merged h nk nn m i p⟩
  rintro t ⟨w,s,l,b,r⟩
  exact (cup_ok h ..).mpr (((cup_ok h ..).mp b).imp
    (fun q => e t ⟨w,s,l,q,r⟩) (fun q => d t ⟨w,s,l,q,r⟩))

theorem xor_paired_null (rz : real M z) (n : coinNull M P) :
    coinNull M (fun x => P x ∨ ∃ y, real M y ∧ xorAt M z M.omega x y ∧ P y) := by
  intro k nk
  obtain ⟨U,a,b⟩ := n _ (h.succ_nat nk)
  obtain ⟨V,e⟩ := xor_family h rz U
  refine ⟨cup M V U,xor_pair_small h rz nk e a,?_⟩
  rintro x rx (p|⟨y,ry,c,p⟩)
  · obtain ⟨s,l,u,t⟩ := b x rx p
    exact ⟨s,l,(cup_ok h ..).mpr (.inr u),t⟩
  · obtain ⟨s,l,v,t⟩ := xor_open h e rx c (b y ry p)
    exact ⟨s,l,(cup_ok h ..).mpr (.inl v),t⟩

/-- The paired avoidance used by the diagonal argument needs only ZF. -/
theorem xor_avoid_zf (rz : real M z) (n : coinNull M P) :
    ∃ x y, real M x ∧ real M y ∧
      (∀ i, nat M i → (M.app y i = M.one ↔ ¬ (M.app x i = M.one ↔ M.app z i = M.one))) ∧
      ¬ P x ∧ ¬ P y := by
  obtain ⟨U,a,b⟩ := xor_paired_null h rz n _ (one h).property
  obtain ⟨x,rx,c⟩ := half_avoided h a
  obtain ⟨y,ry,e⟩ := xor_real h rz rx
  exact ⟨x,y,rx,ry,e,fun u => c (b _ rx (.inl u)),fun v => c (b _ rx (.inr ⟨y,ry,e,v⟩))⟩
end Brief824.Degree
