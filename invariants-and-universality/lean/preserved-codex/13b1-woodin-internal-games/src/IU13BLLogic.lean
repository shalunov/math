import IU13BLMeaning

/-! The decision of each row is a genuine ground test. The table for
intersection uses two compatible conditions, even for non-monotone tables. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {n W U R S A B D i j p s X N : M.obj}
open IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU13B1.SmallNames Emb.Eval
variable {E : ZFCModel.{0}} {e : Inclusion M E} {T Y Z L t y z : E.obj}
  {k r u x : M.obj}
variable {P : IU11121.Forcing.Order M.toSets} (C : Presentation P)
  {G : Set M.obj} (g : Generic P G) {F K H V : E.obj}

include g in
theorem neg_meaning (m : Interprets e G T n U F A K)
    (a : AndTable M C.edges U A A D) (b : NegTable M C.edges U D B) (r : minus E F K H) :
    Interprets e G T n U F B H := by
  refine ⟨fun _ h => ((r _).mp h).1,fun s t hs ht v => ?_⟩
  rw [r,and_iff_right ht,m.2 _ _ hs ht v]
  constructor
  · intro no
    obtain ⟨R,d⟩ := M.cut C.carrier (push D (M.env s))
      (fun a => M.atPair (a 1) (a 0) (a 2)) (by int16410)
    change ∀ p, M.mem p R ↔ M.mem p C.carrier ∧ M.atPair D p s at d
    obtain ⟨p,hp,k|k⟩ := g.ground R
    · obtain ⟨q,_,e',_,z,_⟩ := (a _ _ ((diag C).mpr (g.valid _ hp)) hs).mp ((d _).mp k).2
      exact (no ⟨q,g.weaker _ hp _ ((C.edge _ _).mp e'),z⟩).elim
    · refine ⟨_,hp,(b _ _ ((diag C).mpr (g.valid _ hp)) hs).mpr ?_⟩
      intro q h w
      have a := (C.edge _ _).mp h
      exact k q a ((d _).mpr ⟨(C.valid _).mpr a.1,w⟩)
  · rintro ⟨p,hp,u⟩ ⟨q,hq,f⟩
    obtain ⟨x,_,k,c⟩ := g.directed _ hp _ hq
    have no := (b _ _ ((diag C).mpr (g.valid _ hp)) hs).mp u
    have v := (C.edge _ _).mpr c
    exact no x ((C.edge _ _).mpr k) ((a _ _ ((diag C).mpr k.1) hs).mpr ⟨q,q,v,v,f,f⟩)

include g in
theorem and_meaning (m : Interprets e G T n U F A K) (l : Interprets e G T n U F B H)
    (b : AndTable M C.edges U A B D) (r : meet E K H V) :
    Interprets e G T n U F D V := by
  refine ⟨fun _ h => m.1 _ ((r _).mp h).1,fun s t hs ht v => ?_⟩
  rw [r,m.2 _ _ hs ht v,l.2 _ _ hs ht v]
  constructor
  · rintro ⟨⟨p,hp,a⟩,q,hq,c⟩
    obtain ⟨x,hx,w,y⟩ := g.directed _ hp _ hq
    exact ⟨_,hx,(b _ _ ((diag C).mpr w.1) hs).mpr
      ⟨p,q,(C.edge _ _).mpr w,(C.edge _ _).mpr y,a,c⟩⟩
  · rintro ⟨p,hp,k⟩
    obtain ⟨q,u,a,c,f,r'⟩ := (b _ _ ((diag C).mpr (g.valid _ hp)) hs).mp k
    exact ⟨⟨_,g.weaker _ hp _ ((C.edge _ _).mp a),f⟩,
      _,g.weaker _ hp _ ((C.edge _ _).mp c),r'⟩

end IU13B1.Large.Lift
