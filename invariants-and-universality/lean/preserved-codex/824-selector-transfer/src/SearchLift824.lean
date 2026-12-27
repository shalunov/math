import SearchRead824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

open Bad
variable (j : Inner N M)

theorem port_up (a b i : O N) :
    port j.outside (up j a) (up j b) (up j i) = up j (port j.inside a b i) := by
  rw [port,port,Bad.address,Bad.address]

theorem tied_up (a b i k : O N) :
    tied j.outside (up j a) (up j b) (up j i) (up j k) ↔ tied j.inside a b i k := by
  obtain ⟨z,o,_⟩ := starts j
  rw [tie_iff,tie_iff,z,o]
  constructor
  · rintro ⟨v,e,f⟩
    obtain ⟨t,rfl⟩ := onto j v
    rw [port_up,same_number] at e f
    exact ⟨_,e,f⟩
  · rintro ⟨t,rfl,rfl⟩
    exact ⟨up j t,(port_up ..).symm,(port_up ..).symm⟩

theorem gate_up (i : O N) : gate M (up j i) ↔ gate N i := by
  obtain ⟨a,k,rfl⟩ := decompose j.inside i
  rw [← Bad.address,gate_ok,gate_ok]
  change (¬ M.mem (j.i a.val) M.two) ↔ ¬N.mem a.val N.two
  rw [← j.two,j.mem]

theorem scheme_up {D : System N} {p q d : N.obj} (cp : code N p) (cq : code N q)
    (cd : code N d) (s : scheme j.inside D p q d) :
    scheme j.outside (lift j D) (j.i p) (j.i q) (j.i d) := by
  obtain ⟨z,o,t⟩ := starts j
  have m : ∀ A i, Holds M (j.i A) (up j i) ↔ Holds N A i := fun _ _ => j.mem ..
  have r : ∀ A i k, Arc M (j.i A) (up j i) (up j k) ↔ Arc N A i k := fun _ _ _ => j.at_pair ..
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    obtain ⟨i,rfl⟩ := onto j x
    simp only [lift,m]
    exact s.1 i
  · intro x y
    obtain ⟨i,rfl⟩ := onto j x
    obtain ⟨k,rfl⟩ := onto j y
    simp only [lift,r,s.2.1,shared,z,o,t,tied_up]
  · intro a x
    obtain ⟨b,rfl⟩ := onto j a
    obtain ⟨i,rfl⟩ := onto j x
    simp only [lift,Bad.address,m,s.2.2.1,active,z,o,t,same_number,gate_up]
  · intro a x b y
    obtain ⟨c,rfl⟩ := onto j a
    obtain ⟨i,rfl⟩ := onto j x
    obtain ⟨l,rfl⟩ := onto j b
    obtain ⟨k,rfl⟩ := onto j y
    simp only [lift,Bad.address,r,s.2.2.2,z,o,t,same_number]
    simp only [up,j.edge_iff cp.1,j.edge_iff cq.1,j.edge_iff cd.1]
end Brief824.Game
