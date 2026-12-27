import IU13BLzSeparation

/-! Restrict the actual graph to a Borel event on the second axis. -/
namespace IU13B.ModelBT.Line.Lz
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {L : Line M} {t b P T g f A V X S W : M.obj}

theorem event_diff (s : SigmaOn M X S) (ha : M.mem A S) (hw : M.mem W S) :
    ∃ E, M.mem E S ∧ ∀ z, M.mem z E ↔ M.mem z A ∧ ¬ M.mem z W := by
  obtain ⟨U,m,p⟩ := s.compl _ ha
  obtain ⟨D,d,h⟩ := sum_borel s m hw
  obtain ⟨E,r,w⟩ := s.compl _ d
  refine ⟨E,r,fun z => (w z).trans ?_⟩
  rw [h,p]
  constructor
  · exact fun a => ⟨Classical.byContradiction (fun n => a.2 (.inl ⟨a.1,n⟩)),
      fun g => a.2 (.inr g)⟩
  · exact fun a => ⟨s.sets A ha _ a.1,fun y => y.elim (fun g => g.2 a.1) a.2⟩

theorem event_meet (s : SigmaOn M X S) (ha : M.mem A S) (hw : M.mem W S) :
    ∃ E, M.mem E S ∧ ∀ z, M.mem z E ↔ M.mem z A ∧ M.mem z W := by
  obtain ⟨U,m,p⟩ := s.compl _ hw
  obtain ⟨E,r,w⟩ := event_diff s ha m
  refine ⟨E,r,fun z => (w z).trans ?_⟩
  rw [p]
  exact and_congr_right fun a =>
    ⟨fun n => Classical.byContradiction fun k => n ⟨s.sets A ha _ a,k⟩,
      fun k p' => p'.2 k⟩

def Slice (M : ZFCModel.{u}) (f V W : M.obj) : Prop :=
  ∀ z, M.mem z W ↔ M.mem z f ∧ ∃ x y, z = M.ordered x y ∧ M.mem y V

theorem slice_at (_hf : M.Map f X X) (h : Slice M f V W) (x y : M.obj) :
    M.atPair W x y ↔ M.atPair f x y ∧ M.mem y V := by
  apply (h (M.ordered x y)).trans
  constructor
  · rintro ⟨m,u,v,e,r⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact ⟨m,r⟩
  · exact fun m => ⟨m.1,x,y,rfl,m.2⟩

theorem graph_slice (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (s : Generated M L.X t b) (hp : M.Product L.X L.X P) (hf : M.Map f L.X L.X)
    (h : BorelSquare M P t f) (v : M.mem V b) :
    ∃ W, BorelSquare M P t W ∧ M.sub W f ∧ Slice M f V W := by
  obtain ⟨T,S,tp,sp,bp⟩ := square_events M P t
  have graph := (bp f).mpr h
  obtain ⟨B,j⟩ := M.cut (M.power L.X) (push S (M.env f))
    (fun a => ∃ W, M.mem W (a 1) ∧ Slice M (a 2) (a 0) W)
    (by unfold Slice; int16410)
  have iff (U) : M.mem U B ↔ M.sub U L.X ∧ ∃ W, M.mem W S ∧ Slice M f U W :=
    (j U).trans (and_congr (M.laws.power_spec _ _) Iff.rfl)
  have op : M.sub t B := by
    intro U hu
    obtain ⟨R,r,product,_⟩ := rectangle top hp (full_open l top) hu
    obtain ⟨W,m,a⟩ := event_meet sp.sigma graph (sp.opens R ((tp _).mpr r))
    refine (iff _).mpr ⟨((top _).mp hu).1,W,m,fun z => (a z).trans (and_congr_right ?_)⟩
    intro hz
    constructor
    · intro y
      obtain ⟨x,w,_,n,e⟩ := (product _).mp y
      exact ⟨x,w,e,n⟩
    · rintro ⟨x,w,rfl,n⟩
      exact (product _).mpr ⟨x,w,(pair_domain hf hz).1,n,rfl⟩
  have sub (U) (m : M.mem U B) := ((iff _).mp m).1
  suffices b' : SigmaOn M L.X B by
    obtain ⟨_,W,m,a⟩ := (iff _).mp (s.least _ b' op _ v)
    exact ⟨W,(bp _).mp m,fun _ e => ((a _).mp e).1,a⟩
  refine ⟨sub,(iff _).mpr ⟨fun _ m => m,f,graph,?_⟩,?_,?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨x,hx,e⟩ := hf.1 _ hz
      exact ⟨hz,x,_,e,(hf.2 _ hx).1⟩
    · exact fun w => w.1
  · intro U hu
    obtain ⟨_,W,m,a⟩ := (iff _).mp hu
    obtain ⟨Z,d⟩ := difference (M := M) L.X U
    obtain ⟨D,n,o⟩ := event_diff sp.sigma graph m
    refine ⟨Z,(iff _).mpr ⟨fun _ e => ((d _).mp e).1,D,n,
      fun z => (o z).trans (and_congr_right ?_)⟩,d⟩
    intro hz
    constructor
    · intro y
      obtain ⟨x,x',e⟩ := hf.1 _ hz
      exact ⟨x,_,e,(d _).mpr ⟨(hf.2 _ x').1,fun m' => y ((a _).mpr ⟨hz,x,_,e,m'⟩)⟩⟩
    · rintro ⟨x,w,rfl,p⟩ z'
      exact ((d _).mp p).2 (((slice_at hf a x w).mp z').2)
  · intro e he
    obtain ⟨U,hu,q⟩ := union_set he sub
    obtain ⟨r,R⟩ := M.relate M.omega S (push e (M.env f))
      (fun a => ∃ D, M.atPair (a 2) (a 0) D ∧ Slice M (a 3) D (a 1))
      (by unfold Slice; int16410)
    change M.Rel M.omega S r (fun i W => ∃ D, M.atPair e i D ∧ Slice M f D W) at R
    obtain ⟨g,m,z⟩ := select R fun i hi => by
      obtain ⟨_,W,n,a⟩ := (iff _).mp (he.2 _ hi).1
      exact ⟨W,n,_,(he.2 _ hi).2,a⟩
    have sel (i) (hi : M.mem i M.omega) : Slice M f (M.app e i) (M.app g i) := by
      obtain ⟨D,w,p⟩ := z _ hi
      rw [map_at he w]
      exact p
    obtain ⟨W,w,a⟩ := sp.sigma.union g m
    refine ⟨U,(iff _).mpr ⟨hu,W,w,fun v' => (a _).trans ?_⟩,q⟩
    constructor
    · rintro ⟨i,hi,n⟩
      obtain ⟨u,x,y,t',p⟩ := (sel _ hi _).mp n
      exact ⟨u,x,y,t',(q _).mpr ⟨i,hi,p⟩⟩
    · rintro ⟨u,x,y,t',p⟩
      obtain ⟨i,hi,n⟩ := (q _).mp p
      exact ⟨i,hi,(sel _ hi _).mpr ⟨u,x,y,t',n⟩⟩

end IU13B.ModelBT.Line.Lz
