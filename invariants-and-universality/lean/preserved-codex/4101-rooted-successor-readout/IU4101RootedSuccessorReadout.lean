import IU4101SemanticSuccessor

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101ChartLift
open IU4101ThirdPrefixNames IU4101ThirdPrefixReadout IU4101FirstAddressRanks IU4101SemanticSuccessor
open IU4101SuccessorPrefix IU4102.Native Classical
noncomputable section
namespace IU4101RootedSuccessorReadout
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 21000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

/-- General nominal root-roster decoder; no no-parent assumption is
    inferred from absence of raw positional tests. The original fixed
    hardware must have an independently checked no-physical-parent result. -/
theorem actual_root_roster (P : RawPlan M)
    {L C E Q W T A G K M' B F' S Y p i j g h d D J prev f : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (root : ∀ Z, IU4102.val T j Z → ∀ k r m, ¬ ParentCoord Z k r m)
    (ia : M.mem i P.a) (ja : M.mem j P.a) (sj : IU4102.succ i j)
    (vg : IU4102.val G i g) (vh : IU4102.val K i h) (vd : IU4102.val A i d)
    (vj : IU4102.val B D J) (vp : IU4102.val J i prev) (vf : IU4102.val J j f) :
    SecondRoster M.omega C i j g h d D prev f := by
  let b := diagram.toFixedBank
  let hw := b.toFixedHardware
  obtain ⟨dx,e⟩ := (b.eval _ _).mp vj
  have raw := (b.raw D).mp dx
  obtain ⟨R,pr,tf,Z,masks,prev',g',h',d',jZ,im,zp,zg,zh,zd,addr⟩ :=
    actual_successor_eval_read P e ja sj vf
  have mg := raw.successor j i masks im sj
  have em := read_old raw.family im
  subst masks
  have eq := IU4103.unique e.1 ((IU4103.valPast pr).mp zp).2 vp
  subst prev'
  have eg := IU4103.unique hw.first zg vg
  have eh := IU4103.unique hw.second zh vh
  have ed := IU4103.unique hw.defaults zd vd
  subst g' h' d'
  refine ⟨tf,(e.2 _ _ ia vp).choose_spec.2.1,mg,fun k x kx => ?_⟩
  obtain ⟨U,m,ku,s,pu⟩ := ((addr.2 _ _).mp kx).2
  have em := read_old mg ku
  subst U
  refine ⟨m,?_,pu⟩
  rcases s with ⟨_,present⟩|⟨v,pc,_⟩
  · exact present
  · obtain ⟨j',n,_,_,_,par,_,_,_,_⟩ := pc
    exact (root Z jZ k j' n par).elim

theorem selected_match {C E i D U f t V W : M.obj}
    (b : ValueBank M) (fD : RankedRoster M.omega C i f) (tU : RankedRoster M.omega C i t)
    (subV : IU4102.sub V M.omega)
    (eq : ∀ k l : N M, IU4102.rel E i (read M f k.v) (read M t l.v) ↔
      b.value D k = b.value U l) :
    SelectedMatch E i V W f t ↔ M.sub (selected b D V) (selected b U W) := by
  constructor
  · intro h x hx
    obtain ⟨k,km,rfl⟩ := (selected_membership b D V _).mp hx
    have kf := legal_read_old fD k.ok
    obtain ⟨l,y,lW,ty,rel⟩ := h _ _ km kf
    let l' : N M := ⟨l,(IU4103.typed tU ty).1⟩
    have e := (eq k l').mp ((read_old tU ty).symm ▸ rel)
    exact (selected_membership b U W _).mpr ⟨l',lW,e⟩
  · intro h k x kV kx
    let k' : N M := ⟨k,subV k kV⟩
    have v : M.mem (b.value D k') (selected b D V) := (selected_membership b D V _).mpr ⟨k',kV,rfl⟩
    obtain ⟨l,lW,r⟩ := (selected_membership b U W _).mp (h _ v)
    exact ⟨l.v,_,lW,legal_read_old tU l.ok,(read_old fD kx) ▸ ((eq k' l).mpr r)⟩

/-- Exact comparison at a rooted successor from any actual nominal
    preceding bank. This identifies the same real evaluator readouts,
    not a new equivalent but disconnected quotient model. -/
theorem root_value_eq {P : RawPlan M} {L C E Q i j g h d D U f t prev prev' k l x y : M.obj}
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (ia : M.mem i P.a) (ja : M.mem j P.a) (sj : IU4102.succ i j)
    (tag : BinaryRankTags C E i g h)
    (fD : SecondRoster M.omega C i j g h d D prev f)
    (tU : SecondRoster M.omega C i j g h d U prev' t)
    (b : ValueBank M)
    (eq : ∀ k l : N M, IU4102.rel E i (read M prev k.v) (read M prev' l.v) ↔ b.value D k = b.value U l)
    (kx : IU4102.val f k x) (ly : IU4102.val t l y) :
    IU4102.rel E j x y ↔ selected b D (read M (read M D j) k) =
      selected b U (read M (read M U j) l) := by
  obtain ⟨m,hm,hx⟩ := fD.2.2.2 _ _ kx
  obtain ⟨n,hn,hy⟩ := tU.2.2.2 _ _ ly
  have sym := (IU4101.towerEquiv P.H tw lad ha (.inl ia)).2.1
  have refl := (IU4101.towerEquiv P.H tw lad ha (.inl ia)).1
  have mN := (parentMarkerEq tag refl sym hm hn).mpr trivial
  have h1 := (IU4103.typed fD.1 kx).1
  have h2 := (IU4103.typed tU.1 ly).1
  have sw := (IU4103.typed fD.2.2.1 (legal_read_old fD.2.2.1 h1)).2
  have tw' := (IU4103.typed tU.2.2.1 (legal_read_old tU.2.2.1 h2)).2
  have p := paddedMarkerHit P.hw sw tw' tag.first fD.2.1 tU.2.1 sym tag.firstEq
    (fun _ _ v => markerApart tag v hm) (fun _ _ v => markerApart tag v hn) hx.2 hy.2
  have q := paddedMarkerHit P.hw tw' sw tag.first tU.2.1 fD.2.1 sym tag.firstEq
    (fun _ _ v => markerApart tag v hn) (fun _ _ v => markerApart tag v hm) hy.2 hx.2
  have r := selected_match (W:=read M (read M U j) l) b fD.2.1 tU.2.1 sw eq
  have s := selected_match (W:=read M (read M D j) k) b tU.2.1 fD.2.1 tw'
    (fun k l => ⟨fun u => ((eq l k).mp (sym _ _ u)).symm,fun u => sym _ _ ((eq l k).mpr u.symm)⟩)
  refine (successorRosterKernel P.H tw (.inl ja) sj hx.1 hy.1).trans ⟨?_,?_⟩
  · rintro ⟨u,v⟩
    have ru := r.mp (p.mp u).1
    have sv := s.mp (q.mp v).1
    exact M.ext _ _ fun x => ⟨ru x,sv x⟩
  · intro h
    exact ⟨p.mpr ⟨r.mpr (fun x hx => h ▸ hx),mN⟩,q.mpr ⟨s.mpr (fun x hx => h.symm ▸ hx),sym _ _ mN⟩⟩

end IU4101RootedSuccessorReadout
