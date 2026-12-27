import IU13BLLogic

/-! Witness transfer for a quantified coordinate. A witness in the
target need only be named somewhere in the target domain. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {n W U R S A B D i j p s X N : M.obj}
open IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU13B1.SmallNames Emb.Eval
variable {E : ZFCModel.{0}} {e : Inclusion M E} {T Y Z L t y z : E.obj}
  {k r u x : M.obj}
variable {P : IU11121.Forcing.Order M.toSets} (C : Presentation P)
  {G : Set M.obj} (g : Generic P G) {F K H V : E.obj}

include g in
theorem ex_meaning (u : Tuples M n W U) (tx : M.isTrans W) (w : World E T (e.j W) Y)
    (v : codes E (e.j n) Y F) (mi : M.mem i n) (m : Interprets e G T n U F A K)
    (b : ExTable M C.edges n U i A B) (r : project E (e.j n) Y K (e.j i) H) :
    Interprets e G T n U F B H := by
  refine ⟨fun s h => ?_,fun s t hs ht a => ?_⟩
  · obtain ⟨_,_,z,_⟩ := (r _).mp h
    exact (v s).mpr z
  rw [r]
  constructor
  · rintro ⟨z,zk,_,zm,off⟩
    obtain ⟨x,hx,h⟩ := (w _).mp (zm.2 _ ((e.mem _ _).mpr mi)).1
    obtain ⟨k,mk,rfl⟩ := (e.members _ _).mp hx
    obtain ⟨y,my,d,eq⟩ := u.2.2 _ mi _ hs _ mk
    have l : ReadsAs e T n y z := by
      intro j mj
      by_cases ne : j = i
      · subst j
        rwa [eq]
      rw [← d _ mj ne,← off _ ((e.mem _ _).mpr mj) (fun p => ne (e.inj _ _ p))]
      exact a _ mj
    obtain ⟨p,hp,k'⟩ := (m.2 _ _ my (m.1 _ zk) l).mp zk
    exact ⟨_,hp,(b _ _ ((diag C).mpr (g.valid _ hp)) hs).mpr ⟨_,my,d,k'⟩⟩
  · rintro ⟨p,hp,k⟩
    obtain ⟨y,my,d,f⟩ := (b _ _ ((diag C).mpr (g.valid _ hp)) hs).mp k
    obtain ⟨z,zm,l⟩ := as_tuple (u.1 _ my) tx w
    refine ⟨z,(m.2 _ _ my ((v _).mpr zm) l).mpr ⟨_,hp,f⟩,(v _).mp ht,zm,?_⟩
    intro x hx ne
    obtain ⟨j,mj,rfl⟩ := (e.members _ _).mp hx
    have q := a _ mj
    rw [d _ mj (fun eq => ne (congrArg e.j eq))] at q
    exact q.unique (l _ mj)

end IU13B1.Large.Lift
