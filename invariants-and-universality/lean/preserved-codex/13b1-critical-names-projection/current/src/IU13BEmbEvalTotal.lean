import IU13BEmbEvalGraph

/-! Totality of the evaluation graph on every internal transitive set.
An active child is three membership steps below its parent. The two
intermediate sets in a Kuratowski pair must also enter the application
of internal Foundation. -/
namespace IU13B1.Large.Emb.Eval
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {L F D W a b x y B : M.obj}

theorem minimal_child (t : M.isTrans D) (s : M.sub B D) (ha : M.mem a B) (L : M.obj) :
    ∃ z, M.mem z B ∧ ∀ b, Child M L z b → ¬M.mem b B := by
  obtain ⟨U,u⟩ := M.cut D (M.env B)
    (fun v => M.mem (v 0) (v 1) ∨ ∃ m, M.mem m (v 0) ∧
      (M.mem m (v 1) ∨ ∃ n, M.mem n m ∧ M.mem n (v 1))) (by int16410)
  change ∀ z, M.mem z U ↔ M.mem z D ∧ (M.mem z B ∨ ∃ m, M.mem m z ∧
    (M.mem m B ∨ ∃ n, M.mem n m ∧ M.mem n B)) at u
  have incl (z : M.obj) (m : M.mem z B) : M.mem z U :=
    (u z).mpr ⟨s _ m,.inl m⟩
  obtain ⟨z,hz,low⟩ := M.laws.foundation U (nonempty_set (incl a ha))
  obtain ⟨zd,zs⟩ := (u _).mp hz
  refine ⟨z,?_,?_⟩
  · rcases zs with k | ⟨m,l,k | ⟨n,mn,nb⟩⟩
    · exact k
    · exact (low m l (incl m k)).elim
    · exact (low m l ((u m).mpr ⟨t z zd m l,.inr ⟨n,mn,.inl nb⟩⟩)).elim
  · rintro b ⟨p,_,e⟩ m
    exact low _ e ((u _).mpr ⟨t z zd _ e,.inr ⟨M.pair b b,
      (M.laws.pair_spec _ _ _).mpr (.inl rfl),.inr ⟨b,(M.laws.pair_spec _ _ _).mpr (.inl rfl),m⟩⟩⟩)

theorem total (t : M.isTrans D) (L : M.obj) (ha : M.mem a D) :
    ∃ x, Value M L a x := by
  obtain ⟨B,cut⟩ := M.cut D (M.env L) _ (dSome M 1 0).neg
  change ∀ z, M.mem z B ↔ M.mem z D ∧ ¬∃ x, Value M L z x at cut
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,hz,low⟩ := minimal_child t (fun _ h => ((cut _).mp h).1)
    ((cut _).mpr ⟨ha,bad⟩) L
  obtain ⟨zd,fail⟩ := (cut z).mp hz
  obtain ⟨F,_,_,r,_⟩ := graph M D L
  exact fail (parent r t zd (fun b e => Classical.byContradiction fun k =>
    low b e ((cut _).mpr ⟨e.inside t zd,k⟩)))

def Computes (M : ZFCModel.{u}) (D L v : M.obj) :=
  ∀ a, M.mem a D → ∀ y, M.mem y (M.app v a) ↔
    ∃ b p, M.mem b D ∧ M.mem p L ∧ M.atPair a b p ∧ M.app v b = y

theorem evaluation (t : M.isTrans D) (L : M.obj) :
    ∃ v r, M.Map v D r ∧ Computes M D L v := by
  obtain ⟨v,r,q,_,range⟩ := graph M D L
  obtain ⟨hm,val⟩ := q.map (fun a ha => by
    obtain ⟨x,u⟩ := total t L ha
    exact ⟨x,(range x).mpr ⟨_,ha,u⟩,u,fun z _ w => w.unique u⟩)
  refine ⟨v,r,hm,fun a ha y => ?_⟩
  constructor
  · intro m
    obtain ⟨b,e,w⟩ := (val a ha).children.2 y m
    have hb := e.inside t ha
    obtain ⟨p,hp,h⟩ := e
    exact ⟨b,p,hb,hp,h,(val b hb).unique w⟩
  · rintro ⟨b,p,hb,hp,e,rfl⟩
    obtain ⟨z,u,m⟩ := (val a ha).children.1 b ⟨p,hp,e⟩
    rwa [(val b hb).unique u]

theorem internal_valuation (t : M.isTrans D) (L : M.obj) :
    ∃ v r, M.Map v D r ∧ ∀ a, M.mem a D → ∀ y, M.mem y (M.app v a) ↔
      ∃ b p, M.mem b D ∧ M.mem p L ∧ M.atPair a b p ∧ M.app v b = y :=
  evaluation t L

theorem graph_partial (t : M.isTrans D) (m : M.Map F D W) (c : Computes M D L F) :
    Partial M L F := by
  intro a x k
  have ha := (pair_domain m k).1
  rw [← map_at m k]
  constructor
  · intro b l
    have hb := l.inside t ha
    obtain ⟨p,hp,e⟩ := l
    exact ⟨_,(m.2 _ hb).2,(c _ ha _).mpr ⟨_,_,hb,hp,e,rfl⟩⟩
  · intro y my
    obtain ⟨b,p,hb,hp,e,rfl⟩ := (c _ ha _).mp my
    exact ⟨_,⟨_,hp,e⟩,(m.2 _ hb).2⟩

theorem val_iff (t : M.isTrans D) (ha : M.mem a D) : M.Val L a x ↔ Value M L a x := by
  constructor
  · rintro ⟨T,f,r,w,l,m,rfl,c⟩
    exact ⟨f,graph_partial w m c,(m.2 _ l).2⟩
  · intro e
    obtain ⟨v,r,m,c⟩ := evaluation t L
    exact ⟨D,v,r,t,ha,m,Value.unique ⟨v,graph_partial t m c,(m.2 _ ha).2⟩ e,c⟩

theorem val_unique (u : M.Val L a x) (v : M.Val L a y) : x = y := by
  have witness : ∃ T, M.isTrans T ∧ M.mem a T := by
    obtain ⟨T,_,_,t,ha,_⟩ := u
    exact ⟨T,t,ha⟩
  obtain ⟨_,t,ha⟩ := witness
  exact ((val_iff t ha).mp u).unique ((val_iff t ha).mp v)

end IU13B1.Large.Emb.Eval
