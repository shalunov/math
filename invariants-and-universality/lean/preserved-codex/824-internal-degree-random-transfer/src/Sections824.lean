import FrozenWires824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {F G : Family M} {L R : Lists M} {c : Context M}
theorem recode (a : coded F) (e : ∀ c i, F c i ↔ G c i) : coded G := by
  obtain ⟨L,d,v,r⟩ := a
  exact ⟨L,d,v,fun c U m i => (r c U m i).trans (e c i)⟩

theorem any_row (R : Wire M) (z : O M → Prop) (a b i : O M) :
    any (taggedRow h a R) z (pair h b i) ↔ b = a ∧ any R z i := by
  simp only [any,taggedRow_iff]
  exact ⟨fun ⟨k,⟨e,t⟩,w⟩ => ⟨e,k,t,w⟩,fun ⟨e,k,t,w⟩ => ⟨k,⟨e,t⟩,w⟩⟩

theorem any_tile (R : Wire M) (z : O M → Prop) (a b d i : O M) :
    any (liftEdge h a d R) z (pair h b i) ↔
      b = a ∧ any R (fun j => z (pair h d j)) i := by
  constructor
  · rintro ⟨_,⟨k,e,j,rfl,u⟩,t⟩
    obtain ⟨rfl,rfl⟩ := (pair_eq h).mp e
    exact ⟨rfl,j,u,t⟩
  · rintro ⟨rfl,j,u,t⟩
    exact ⟨_,⟨_,rfl,_,rfl,u⟩,t⟩

theorem any_union (P Q : Wire M) (v : O M → Prop) (i : O M) :
    any (fun a b => P a b ∨ Q a b) v i ↔ any P v i ∨ any Q v i := by
  constructor
  · rintro ⟨k,(p|q),t⟩
    · exact .inl ⟨k,p,t⟩
    · exact .inr ⟨k,q,t⟩
  · rintro (⟨k,p,t⟩|⟨k,q,t⟩)
    · exact ⟨k,.inl p,t⟩
    · exact ⟨k,.inr q,t⟩

theorem any_comp (P Q : Wire M) (v : O M → Prop) (i : O M) :
    any (compose M P Q) v i ↔ any P (any Q v) i :=
  ⟨fun ⟨l,⟨k,p,q⟩,t⟩ => ⟨k,p,l,q,t⟩,fun ⟨k,p,l,q,t⟩ => ⟨l,⟨k,p,q⟩,t⟩⟩

theorem any_eq (v : O M → Prop) (i : O M) : any Eq v i ↔ v i :=
  ⟨fun ⟨_,e,t⟩ => e.symm ▸ t,fun t => ⟨i,rfl,t⟩⟩
theorem any_none (v : O M → Prop) (i : O M) : ¬any (Game.blank M) v i :=
  fun ⟨_,b,_⟩ => b

theorem partition (c : Context M) (U : c.B.obj) (a : O M) :
    ∃ V, c.B.sub V c.B.omega ∧ valAt c V = fun i => valAt c U (pair h a i) := by
  obtain ⟨V,v,e⟩ := sectionIn c.j.outside (num c a) U
  refine ⟨V,v,funext fun i => propext ?_⟩
  simp only [valAt,e,num,Bad.address]

theorem read_output (g : gives L F) (v : valid L) {U : c.B.obj} (r : reads L c U)
    (i k : O M) (m : L.out i k) : valAt c U k ↔ F c i := by
  obtain ⟨_,_,t⟩ := v.2 i
  rw [← g c U r]
  refine ⟨fun a => ⟨k,m,a⟩,?_⟩
  rintro ⟨l,a,b⟩
  rw [(t l a).trans (t k m).symm] at b
  exact b

theorem read_any (g : gives L F) {U : c.B.obj} (r : reads L c U) :
    any L.out (valAt c U) = F c := funext fun i => propext (g c U r i)

theorem read_not (g : gives L F) (v : valid L) {U : c.B.obj} (r : reads L c U) :
    any L.out (fun k => ¬valAt c U k) = fun i => ¬F c i := by
  apply funext
  intro i
  apply propext
  obtain ⟨k,m,_⟩ := v.2 i
  exact ⟨fun ⟨l,a,b⟩ => (not_congr (read_output g v r _ _ a)).mp b,
    fun n => ⟨k,m,(not_congr (read_output g v r _ _ m)).mpr n⟩⟩
end Brief824.Degree
