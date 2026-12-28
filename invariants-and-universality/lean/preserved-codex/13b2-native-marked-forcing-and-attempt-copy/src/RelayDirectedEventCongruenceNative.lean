import RelayActualDirectedEventsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7500000

open IU16410 IU16410.ZFCModel IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

def LimitEvent (V : ZFCModel.{0}) (L J : V.obj) (same : Bool) (i x k y : V.obj) :=
  ∃ m, EventAt V L J same i x k y m

theorem event_at_given_stage {L J i k m x y f g : V.obj} {same : Bool}
    (d : ActualElementaryDiagram V L J) (iw : V.mem i V.omega) (kw : V.mem k V.omega)
    (mw : V.mem m V.omega) (il : StageLE V i m) (kl : StageLE V k m)
    (ff : StageArrow V J i m f) (gg : StageArrow V J k m g)
    (hx : V.mem x (V.app L i)) (hy : V.mem y (V.app L k)) :
    EventAt V L J same i x k y m ↔ LimitTest V same (V.app f x) (V.app g y) := by
  have fe := d.admissible _ _ _ iw mw il ff
  have ge := d.admissible _ _ _ kw mw kl gg
  constructor
  · rintro ⟨_,_,_,f',g',u,v,fp,gp,fx,gy,test⟩
    have ef := d.unique _ _ _ _ fp ff
    have eg := d.unique _ _ _ _ gp gg
    subst f' g'
    exact (map_at fe.1 fx).symm ▸ ((map_at ge.1 gy).symm ▸ test)
  · intro t
    exact ⟨mw,il,kl,f,g,_,_,ff,gg,(fe.1.2 _ hx).2,(ge.1.2 _ hy).2,t⟩

theorem limit_event_at_arbitrary_receiver
    {L J i k m x y : V.obj} {same : Bool}
    (d : ActualElementaryDiagram V L J)
    (iw : V.mem i V.omega) (kw : V.mem k V.omega)
    (mw : V.mem m V.omega) (im : StageLE V i m) (km : StageLE V k m)
    (hx : V.mem x (V.app L i)) (hy : V.mem y (V.app L k)) :
    LimitEvent V L J same i x k y ↔ EventAt V L J same i x k y m := by
  constructor
  · rintro ⟨j,ev⟩
    have jw := ev.1
    obtain ⟨l,lw,jl,ml⟩ := stages_have_join jw mw
    have a := directed_event_advance (same := same) d iw kw hx hy jw lw ev.2.1 ev.2.2.1 jl
    have b := directed_event_advance (same := same) d iw kw hx hy mw lw im km ml
    exact b.mpr (a.mp ev)
  · exact fun ev => ⟨m,ev⟩

theorem limit_eq_refl {L J i x : V.obj}
    (d : ActualElementaryDiagram V L J) (iw : V.mem i V.omega)
    (xi : V.mem x (V.app L i)) : LimitEvent V L J true i x i x := by
  obtain ⟨f,ff⟩ := d.arrow _ _ iw iw (.inl rfl)
  exact ⟨i,(event_at_given_stage d iw iw iw (.inl rfl) (.inl rfl) ff ff xi xi).mpr rfl⟩

theorem limit_eq_symm {L J i k x y : V.obj}
    (h : LimitEvent V L J true i x k y) : LimitEvent V L J true k y i x := by
  obtain ⟨m,mw,im,km,f,g,u,v,ff,gg,fx,gy,eq⟩ := h
  exact ⟨m,mw,km,im,g,f,v,u,gg,ff,gy,fx,eq.symm⟩

theorem limit_eq_trans {L J i k l x y z : V.obj}
    (d : ActualElementaryDiagram V L J)
    (iw : V.mem i V.omega) (kw : V.mem k V.omega) (lw : V.mem l V.omega)
    (xi : V.mem x (V.app L i)) (yk : V.mem y (V.app L k)) (zl : V.mem z (V.app L l))
    (a : LimitEvent V L J true i x k y) (b : LimitEvent V L J true k y l z) :
    LimitEvent V L J true i x l z := by
  obtain ⟨j,jw,ij,kj⟩ := stages_have_join iw kw
  obtain ⟨m,mw,jm,lm⟩ := stages_have_join jw lw
  have im := stageLE_trans mw ij jm
  have km := stageLE_trans mw kj jm
  obtain ⟨f,ff⟩ := d.arrow _ _ iw mw im
  obtain ⟨g,gg⟩ := d.arrow _ _ kw mw km
  obtain ⟨h,hh⟩ := d.arrow _ _ lw mw lm
  have ftest := (event_at_given_stage d iw kw mw im km ff gg xi yk).mp
    ((limit_event_at_arbitrary_receiver d iw kw mw im km xi yk).mp a)
  have gtest := (event_at_given_stage d kw lw mw km lm gg hh yk zl).mp
    ((limit_event_at_arbitrary_receiver d kw lw mw km lm yk zl).mp b)
  exact ⟨m,(event_at_given_stage d iw lw mw im lm ff hh xi zl).mpr (ftest.trans gtest)⟩

theorem limit_member_congr {L J i i' k k' x x' y y' : V.obj}
    (d : ActualElementaryDiagram V L J)
    (iw : V.mem i V.omega) (iw' : V.mem i' V.omega)
    (kw : V.mem k V.omega) (kw' : V.mem k' V.omega)
    (xi : V.mem x (V.app L i)) (xi' : V.mem x' (V.app L i'))
    (yk : V.mem y (V.app L k)) (yk' : V.mem y' (V.app L k'))
    (a : LimitEvent V L J true i x i' x') (b : LimitEvent V L J true k y k' y') :
    LimitEvent V L J false i x k y ↔ LimitEvent V L J false i' x' k' y' := by
  obtain ⟨j,jw,ij,ij'⟩ := stages_have_join iw iw'
  obtain ⟨l,lw,kl,kl'⟩ := stages_have_join kw kw'
  obtain ⟨m,mw,jm,lm⟩ := stages_have_join jw lw
  have im := stageLE_trans mw ij jm
  have im' := stageLE_trans mw ij' jm
  have km := stageLE_trans mw kl lm
  have km' := stageLE_trans mw kl' lm
  obtain ⟨f,ff⟩ := d.arrow _ _ iw mw im
  obtain ⟨f',ff'⟩ := d.arrow _ _ iw' mw im'
  obtain ⟨g,gg⟩ := d.arrow _ _ kw mw km
  obtain ⟨g',gg'⟩ := d.arrow _ _ kw' mw km'
  have fe : V.app f x = V.app f' x' :=
    (event_at_given_stage d iw iw' mw im im' ff ff' xi xi').mp
      ((limit_event_at_arbitrary_receiver d iw iw' mw im im' xi xi').mp a)
  have ge : V.app g y = V.app g' y' :=
    (event_at_given_stage d kw kw' mw km km' gg gg' yk yk').mp
      ((limit_event_at_arbitrary_receiver d kw kw' mw km km' yk yk').mp b)
  have fwd := (limit_event_at_arbitrary_receiver (same := false) d iw kw mw im km xi yk).trans
    (event_at_given_stage d iw kw mw im km ff gg xi yk)
  have back := (limit_event_at_arbitrary_receiver (same := false) d iw' kw' mw im' km' xi' yk').trans
    (event_at_given_stage d iw' kw' mw im' km' ff' gg' xi' yk')
  have h : LimitTest V false (V.app f x) (V.app g y) ↔ LimitTest V false (V.app f' x') (V.app g' y') := by rw [fe,ge]
  exact fwd.trans (h.trans back.symm)

end IU13B2.Dyadic.InternalTree.Loom
