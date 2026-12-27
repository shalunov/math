import IU13BWGeneric

/-! The image of the same original generic is generic for the ordinal
presentation, without any additional countability or external choice of filter. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}

variable {Q : IU11121.Forcing.Order M.toSets} (C : Presentation Q) {W : Set M.obj}

include g in
theorem trace_generic (m : M.Map f A.carrier b) (inj : M.InjOn f A.carrier)
    (d : LabelOrder A b f C.carrier C.edges) :
    Generic Q (trace M G f) := by
  have valid (p : M.obj) (u : P.valid p) : Q.valid (M.app f p) :=
    (C.valid _).mp ((d.1 _).mpr ⟨p,u,rfl⟩)
  have val : ∀ i ∈ trace M G f, Q.valid i := by
    rintro _ ⟨p,hp,rfl⟩
    exact valid _ (g.valid p hp)
  have le {p q} (t : Refines P p q) : Refines Q (M.app f p) (M.app f q) :=
    (C.edge _ _).mp ((d.refines A inj t.1 t.2.1).mpr t)
  have ground (X : M.obj) : ∃ i ∈ trace M G f, DecidesAt Q (fun x => M.mem x X) i := by
    obtain ⟨L,u⟩ := M.cut A.carrier (push f (M.env X))
      (fun s => ∃ i, M.atPair (s 1) (s 0) i ∧ M.mem i (s 2)) (by int16410)
    change ∀ p, M.mem p L ↔ M.mem p A.carrier ∧ ∃ i, M.atPair f p i ∧ M.mem i X at u
    obtain ⟨p,hp,r⟩ := g.ground L
    refine ⟨M.app f p,⟨p,hp,rfl⟩,?_⟩
    rcases r with h | h
    · obtain ⟨_,i,t,w⟩ := (u _).mp h
      exact .inl ((map_at m t).symm ▸ w)
    · apply Or.inr
      intro i l w
      obtain ⟨q,v,rfl⟩ := (d.1 _).mp ((C.valid _).mpr l.1)
      have a := (A.valid _).mpr v
      exact h q ((d.refines A inj v (g.valid _ hp)).mp ((C.edge _ _).mpr l))
        ((u _).mpr ⟨a,_,(m.2 _ a).2,w⟩)
  refine ⟨?_,val,?_,?_,ground,fun s a => (decisions C val ground s a).1,
    fun s a => (decisions C val ground s a).2⟩
  · obtain ⟨p,hp⟩ := g.nonempty
    exact ⟨_,p,hp,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩ i h
    obtain ⟨q,v,rfl⟩ := (d.1 _).mp ((C.valid _).mpr h.2.1)
    exact ⟨q,g.weaker _ hp _ ((d.refines A inj (g.valid _ hp) v).mp
      ((C.edge _ _).mpr h)),rfl⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    obtain ⟨r,hr,a,c⟩ := g.directed _ hp _ hq
    exact ⟨M.app f r,⟨_,hr,rfl⟩,le a,le c⟩

open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}

def Same (A : Presentation P) {G : Set M.obj} (g : Generic P G)
    (W : Set M.obj) (T : (extension A g).obj) :=
  ∀ x, (extension A g).mem x T ↔ ∃ p ∈ W, check A g p = x

theorem traced (t : LabelFilter A g f T) : Same A g (trace M G f) T := by
  intro x
  rw [t]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,rfl⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨_,hp,rfl⟩

end IU13B1.SmallNames
