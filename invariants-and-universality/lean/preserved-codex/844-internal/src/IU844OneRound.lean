import IU844SplitWord
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D T P I E N W n i m k j coin t Y U F V a d : M}
variable {G : M → M → M → Prop}
set_option maxHeartbeats 24000000
set_option maxRecDepth 7400

theorem Frame.bound (e : Frame w c b D T P I n i E N W t Y G)
    (hf : Fair w c coin) (tc : t ∈ᵐ c) (jw : j ∈ᵐ w) (jN : Sub j N)
    (fy : FuncSpace j b Y) (levels : MissLevels w c D T P F) (fu : App F n U)
    (hor : Horizontal c U t V) (va : App coin V a) (dy : Dyadic w j d) : Sub a d := by
  have zf := e.zf
  have hw := e.hw
  obtain ⟨Z,hz⟩ := zf.sep (fun z => PrefixEq t z j) W (by apply FO.pref <;> inside)
  obtain ⟨X,hx⟩ := zf.sep (fun s => ∃ r, r ∈ᵐ V ∧ PrefixEq s r N) W
    (by repeat' first | apply FO.pref | in_step)
  have xw : Sub X W := fun s hs => ((hx s).1 hs).1
  have zw : Sub Z W := fun z h => ((hz z).1 h).1
  obtain ⟨m,mw,_,eq⟩ := hf.wordEquip zf hw e.nw' e.bits e.words
  have fin : FiniteIn w W := ⟨m,mw,eq⟩
  have fx := finiteBelow zf hw fin (xw.embeds zf)
  have fz := finiteBelow zf hw fin (zw.embeds zf)
  have inj : Injection X Z := by
    refine (fx.compare fz zf hw).resolve_right ?_
    intro proper
    obtain ⟨Q,q⟩ := zf.product X Y
    obtain ⟨R,r⟩ := zf.product Z Y
    have mt := (e.space t).1 tc
    obtain ⟨u,mu,_⟩ := zf.initial mt (zf.natSub hw jw)
    have ny : InhabitedSet Y := ⟨u,(fy u).2 mu⟩
    have f := zf.splitWord mt (zf.natSub hw jw) jN e.words fy hz r
    have g := e.compress levels fu hor xw (fun s hs => ((hx s).1 hs).2) q
    exact fin.notProper zf hw (((proper.product zf ny r q).pre zf f).post zf g)
  obtain ⟨A,v,ca,av,dy'⟩ := hf.2 j t jw tc
  obtain rfl := dy.unique dy' zf hw
  have bz := zf.byWords hw e.space e.nw' e.words jN hz ca
  obtain ⟨H,hH⟩ := zf.sep (fun r => ∃ s, s ∈ᵐ X ∧ PrefixEq s r N) c
    (by repeat' first | apply FO.pref | in_step)
  have op : OpenSet w c H := by
    refine ⟨fun r rh => ((hH r).1 rh).1,?_⟩
    intro r rh
    obtain ⟨_,s,sx,sr⟩ := (hH r).1 rh
    exact ⟨N,e.nw',fun x xc rx => (hH x).2 ⟨xc,s,sx,sr.trans rx⟩⟩
  have sub : Sub V H := by
    intro r rv
    have rc := ((hor r).1 rv).1
    obtain ⟨s,ms,sr⟩ := zf.initial ((e.space r).1 rc) (zf.natSub hw e.nw')
    exact (hH r).2 ⟨rc,s,(hx s).2 ⟨(e.words s).2 ms,r,rv,sr⟩,sr⟩
  obtain ⟨_,be,law⟩ := hf.1.1
  obtain ⟨p,hp⟩ := law.2.1.total (be.2.1 H op)
  exact (law.mono zf hw sub va hp).trans
    (hf.atomOrder zf hw e.space e.bits e.nw' e.words xw zw hH bz inj hp av)

theorem Experiment.oneRound (e : Experiment w c b D T I P n i G)
    (hf : Fair w c coin) (tc : t ∈ᵐ c) (sj : Succ n j)
    (levels : MissLevels w c D T P F) (fu : App F n U)
    (hor : Horizontal c U t V) (va : App coin V a) (dy : Dyadic w j d) : Sub a d := by
  have jw := e.zf.smem e.hw e.nw sj
  obtain ⟨N,nw,jN,ready⟩ := e.horizon jw
  obtain ⟨W,fw⟩ := e.zf.mapsSpace N b
  obtain ⟨Y,fy⟩ := e.zf.mapsSpace j b
  obtain ⟨E,enc⟩ := e.encoders hf sj fy tc nw
  have f : Frame w c b D T P I n i E N W t Y G := ⟨e,nw,fw,ready,enc⟩
  exact f.bound hf tc jw jN fy levels fu hor va dy

end IU844
