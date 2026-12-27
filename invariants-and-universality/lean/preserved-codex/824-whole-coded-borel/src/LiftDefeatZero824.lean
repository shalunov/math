import AlgStride824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M N : Sets.{u}} (h : ZF M)
variable {W E p u F G k l : M.obj} {F' G' : N.obj}

namespace LiftPlay
include h

theorem trivial_base :
    ∃ x, real M x ∧ ∀ i, nat M i → M.app x i = M.empty := by
  have z : M.mem M.empty M.two := (h.succ_iff ..).mpr (.inr (h.zero_le h.zero_nat))
  exact h.tabulate (D:=M.omega) (Y:=M.two)
    (fun _ y => y = M.empty) (.eq 0 3) (fun _ => M.empty)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ => ⟨M.empty,z,rfl,fun _ e => e⟩)

/-- A two-instruction program consumes the input, leaving zero in register zero. -/
theorem below_each {x y : M.obj} (a : ∀ i, nat M i → M.app x i = M.empty)
    (ry : real M y) : tle M x y := by
  let op : Nat → Nat := fun i => if i = 0 then 1 else 0
  let reg : Nat → Nat := fun i => if i = 0 then 0 else 1
  let yes : Nat → Nat := fun i => if i = 0 then 2 else 0
  obtain ⟨q,p,z,w⟩ := fixed_program h op reg yes (fun _ => 1) 2
  refine ⟨_,_,_,_,_,p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2,?_⟩
  intro i ni
  obtain ⟨J,m,e⟩ := affine_step h false
  obtain ⟨D,o⟩ := orbit_exists h m
  have u : reached q y i M.empty M.empty (M.app D i) := by
    refine consume h p ry m o ni ?_
    intro c b nc nb t
    rw [e _ nb]
    exact read_inc h (w 1 (by decide)) (read_take h (w 0 (by decide)) nc t)
  apply landed (b:=M.app D i) _ z
  rw [a i ni]
  exact read_dec h (w 0 (by decide)) u

omit h in
theorem event_universal (j : Inner M N) {q : M.obj} (cq : code M q) :
    (∀ x, real M x → event M q x) →
    (∀ x, real N x → event N (j.i q) x) := by
  intro a x rx
  obtain ⟨b,r,t⟩ := trivial_base j.inside
  have u : ∀ n, nat N n → N.app (j.i b) n = N.empty := by
    intro n nn
    obtain ⟨k,nk,rfl⟩ := j.nat_back nn
    rw [j.app r nk,t k nk,j.empty]
  exact (Run.diagonal_cone j cq r).mpr (fun y ry _ =>
    a y ry) _ rx (below_each j.outside u rx)
end LiftPlay

end Brief824.Degree
