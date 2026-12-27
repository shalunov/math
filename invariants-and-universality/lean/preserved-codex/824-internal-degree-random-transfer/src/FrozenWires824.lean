import Frozen824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {B : Sets.{u}} (j : Inner M B)
theorem last_tags : three j.outside = Bad.up j (three j.inside) ∧
    four j.outside = Bad.up j (four j.inside) := by
  exact ⟨Subtype.ext (show B.succ B.two = j.i (M.succ M.two) by rw [j.succ,j.two]),
    Subtype.ext (show B.succ (B.succ B.two) = j.i (M.succ (M.succ M.two)) by
      rw [j.succ,j.succ,j.two])⟩

theorem wire_up {L : Lists M} {K : Lists B} (e : matchesLists j L K) :
    Layer.agrees j (wiring j.inside L) (wiring j.outside K) := by
  intro a b
  obtain ⟨x,i,rfl⟩ := decompose j.inside a
  obtain ⟨y,k,rfl⟩ := decompose j.inside b
  obtain ⟨z,o,t⟩ := Bad.starts j
  obtain ⟨r,s⟩ := last_tags j
  simp only [wiring,← Bad.address,lift_iff,z,o,t,r,s,Bad.same_number,
    e.1 i k,e.2.1 i k,e.2.2.1 i k,e.2.2.2.1 i k,e.2.2.2.2 i k]

theorem expand_up (E : M.obj) : matchesLists j (expand j.inside E) (expand j.outside (j.i E)) := by
  obtain ⟨z,o,t⟩ := Bad.starts j
  obtain ⟨r,s⟩ := last_tags j
  have arc : Layer.agrees j (Arc M E) (Arc B (j.i E)) := fun _ _ => j.at_pair ..
  have gate' : ∀ i, gate B (Bad.up j i) ↔ gate M i := by
    intro i
    obtain ⟨a,k,rfl⟩ := decompose j.inside i
    rw [← Bad.address,gate_ok,gate_ok,← j.two]
    exact not_congr (j.mem ..)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i k
    simp only [expand,r,z,Bad.address,Bad.same_number]
  · intro i k
    simp only [expand,r,o,Bad.address,Bad.same_number]
  · intro i k
    obtain ⟨a,b,rfl⟩ := decompose j.inside i
    obtain ⟨d,l,rfl⟩ := decompose j.inside k
    simp only [expand,← Bad.address,lift_iff,r,s,Bad.same_number,arc b l]
  · intro i k
    obtain ⟨a,b,rfl⟩ := decompose j.inside i
    obtain ⟨d,l,rfl⟩ := decompose j.inside k
    simp only [expand,← Bad.address,lift_iff,r,s,Bad.same_number,gate']
  · intro i k
    simp only [expand,r,t,Bad.address,Bad.same_number]

def atCode (p : M.obj) (c : Context M) (i : O M) :=
  eval c.B (c.j.i p) c.x c.y (num c i).val

include h
theorem graph_reads {p E : M.obj} (cp : code M p)
    (r : ∀ x y : O M, edge M p x.val y.val ↔ Arc M E x y) :
    gives (expand h E) (atCode p) := by
  intro c U a i
  have s := (reads_iff (expand_up c.j E) U).mpr a
  have t : ∀ n k : O c.B, edge c.B (c.j.i p) n.val k.val ↔ Arc c.B (c.j.i E) n k := by
    intro m n
    obtain ⟨x,rfl⟩ := Bad.onto c.j m
    obtain ⟨y,rfl⟩ := Bad.onto c.j n
    exact (c.j.edge_iff cp.1 ..).trans ((r x y).trans (c.j.at_pair ..).symm)
  obtain ⟨V,g,u⟩ := recovered c.j.outside s t
  have b := (c.j.code_iff _).mpr cp
  rw [atCode,emitted c.j.outside b c.rx c.ry g,u]
  change (∃ k, k = pair h (three h) (pair h (two h) i) ∧ valAt c U k) ↔ _
  simp only [exists_eq_left,valAt,num,(Bad.starts c.j).2.2,(last_tags c.j).1,Bad.address]

theorem given {p : M.obj} (cp : code M p) : coded (atCode p) := by
  obtain ⟨E,w,r⟩ := readCode h cp
  obtain ⟨d,v⟩ := expanded h w
  exact ⟨_,d,v,graph_reads h cp r⟩

theorem export_code {F : Family M} (a : coded F) :
    ∃ p, code M p ∧ ∀ c i, atCode p c i ↔ F c i := by
  obtain ⟨L,d,v,g⟩ := a
  obtain ⟨p,cp,t⟩ := record h (wiring_in h d) (wiring_wf h v)
  refine ⟨p,cp,?_⟩
  intro c i
  obtain ⟨X,_,u⟩ := stored_lift c.j d.1
  obtain ⟨Y,_,b⟩ := stored_lift c.j d.2.1
  obtain ⟨P,_,e⟩ := stored_lift c.j d.2.2.1
  obtain ⟨Q,_,f⟩ := stored_lift c.j d.2.2.2.1
  obtain ⟨R,_,k⟩ := stored_lift c.j d.2.2.2.2
  let K : Lists c.B := ⟨X,Y,P,Q,R⟩
  have o : matchesLists c.j L K := ⟨u,b,e,f,k⟩
  have w := valid_up c.j o d v
  have z : ∀ n m : O c.B, edge c.B (c.j.i p) n.val m.val ↔ wiring c.j.outside K n m := by
    intro n m
    obtain ⟨x,rfl⟩ := Bad.onto c.j n
    obtain ⟨y,rfl⟩ := Bad.onto c.j m
    exact (c.j.edge_iff cp.1 ..).trans ((t x y).trans (wire_up c.j o x y).symm)
  have pc := (c.j.code_iff _).mpr cp
  obtain ⟨V,s,_⟩ := Circuit.semantics c.j.outside pc c.rx c.ry
  obtain ⟨U,l,n⟩ := UnionCode.solution c.j.outside s z w
  rw [atCode,emitted c.j.outside pc c.rx c.ry s,n]
  exact (any_up c.j k (Holds c.B U) i).trans (g c U ((reads_iff o _).mp l) i)
end Brief824.Degree
