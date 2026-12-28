import IU13BPrepareClosed

namespace IU13B1.Prepare
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU11121.Forcing IU11121.Extension
open IU13B.ModelBT.Line.Lz IU13B1.Large
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A D X T C R S Q U Y H V F B I W K Z i j n f d p q x y a b : M.obj}
set_option maxHeartbeats 1300000

def Found (M : ZFCModel.{0}) (E R i p x : M.obj) :=
  ∃ q z, M.atPair E p q ∧ z = M.ordered i q ∧ M.atPair R z x

def Decision (M : ZFCModel.{0}) (E R X i p : M.obj) :=
  (∃ x, M.mem x X ∧ Found M E R i p x) ∨
  ∀ q, M.atPair E q p → ∀ x, M.mem x X → ¬Found M E R i q x

theorem decision_dense (i p X R : M.obj) (hp : P.valid p) :
    ∃ q, Refines P q p ∧ Decision M L.edges R X i q := by
  by_cases pos : ∃ q x, M.atPair L.edges q p ∧ M.mem x X ∧ Found M L.edges R i q x
  · obtain ⟨q,x,t,r,s⟩ := pos
    exact ⟨_,(L.edge _ _).mp t,.inl ⟨x,r,s⟩⟩
  exact ⟨_,self hp,.inr fun q t x r s => pos ⟨q,x,t,r,s⟩⟩

include g in
theorem ground_choices (closed : ClosedOrder L) (X R : M.obj)
    (hit : ∀ i, M.mem i M.omega → ∃ x, M.mem x X ∧ ∃ q ∈ G, M.atPair R (M.ordered i q) x) :
    ∃ f, M.Map f M.omega X ∧ ∀ i, M.mem i M.omega →
      ∃ q ∈ G, M.atPair R (M.ordered i q) (M.app f i) := by
  obtain ⟨D,d⟩ := M.relate M.omega L.carrier (push L.edges (push R (M.env X)))
    (fun s => Decision M (s 2) (s 3) (s 4) (s 0) (s 1)) (by unfold Decision Found; int16410)
  change M.Rel M.omega L.carrier D (Decision M L.edges R X) at d
  obtain ⟨p,hp,cover⟩ := fusion L g closed (D := D) (by
    intro i hi p v
    obtain ⟨q,u,h⟩ := decision_dense L i p X R v
    exact ⟨q,u,(d.2 _ _ hi ((L.valid _).mpr u.1)).mpr h⟩)
  obtain ⟨B,b⟩ := M.relate M.omega X (push L.edges (push R (M.env p)))
    (fun s => Found M (s 2) (s 3) (s 0) (s 4) (s 1)) (by unfold Found; int16410)
  change M.Rel M.omega X B (fun i x => Found M L.edges R i p x) at b
  obtain ⟨f,m,c⟩ := select b (by
    intro i hi
    obtain ⟨q,k,h⟩ := cover i hi
    have pq := (L.edge _ _).mp k
    rcases (d.2 _ _ hi ((L.valid _).mpr pq.2.1)).mp h with ⟨x,hx,z,_,l,rfl,w⟩|no
    · exact ⟨x,hx,z,_,(L.edge _ _).mpr (pq.trans ((L.edge _ _).mp l)),rfl,w⟩
    obtain ⟨x,hx,z,v,w⟩ := hit i hi
    obtain ⟨u,_,a,t⟩ := g.directed p hp z v
    exact (no u ((L.edge _ _).mpr (a.trans pq)) x hx ⟨z,_,(L.edge _ _).mpr t,rfl,w⟩).elim)
  refine ⟨f,m,fun i hi => ?_⟩
  obtain ⟨q,_,k,rfl,w⟩ := c i hi
  exact ⟨q,g.weaker _ hp _ ((L.edge _ _).mp k),w⟩

theorem no_sequences (closed : ClosedOrder L) (X : M.obj) (F : (extension L g).obj)
    (m : (extension L g).Map F (extension L g).omega (check L g X)) :
    ∃ f, M.Map f M.omega X ∧ ∀ i, M.mem i M.omega →
      (extension L g).app F (check L g i) = check L g (M.app f i) := by
  let E := extension L g
  have nat : check L g M.omega = E.omega := (SmallNames.base L g).natural
  obtain ⟨_,_,R,r⟩ := MeasureRows.rows L g F M.omega X
  obtain ⟨f,l,q⟩ := ground_choices L g closed X R (by
    intro i hi
    have u : E.mem (check L g i) E.omega := by rw [←nat]; exact (old_iff L g _ _).mpr hi
    obtain ⟨x,hx,v⟩ := (old_members L g _ _).mp (m.2 _ u).1
    exact ⟨x,hx,(r _ hi _ hx).mp (by rw [v]; exact (m.2 _ u).2)⟩)
  exact ⟨f,l,fun i hi => map_at m ((r i hi _ (l.2 _ hi).1).mpr (q i hi))⟩

end IU13B1.Prepare
