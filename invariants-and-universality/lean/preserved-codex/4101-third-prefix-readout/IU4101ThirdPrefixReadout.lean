import IU4101ThirdPrefixNames

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101ZeroPrefix
open IU4101FirstSuccessorAlphabet IU4101SuccessorPrefix IU4101ThirdPrefixNames IU4101ChartLift IU4102.Native Classical
noncomputable section
namespace IU4101ThirdPrefixReadout
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 26000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def SecondRoster (w C i j g h d D prev f : M.obj) :=
  RankedRoster w C j f ∧ RankedRoster w C i prev ∧
  IU4102.graph (read M D j) (IU4102.el w) (fun S => IU4102.sub S w) ∧
  ∀ k x, IU4102.val f k x → ∃ m, ParentMarker g h d none m ∧
    PaddedOutput w C i (read M (read M D j) k) prev g m x

theorem actual_second_roster (P : RawPlan M)
    {L C E Q W T A G K M' B F' S Y p z i j g h d D J prev f : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (ia : M.mem i P.a) (ja : M.mem j P.a) (zv : IU4102.void z)
    (si : IU4102.succ z i) (sj : IU4102.succ i j)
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
  rcases s with ⟨_,root⟩|⟨v,pc,_⟩
  · exact root
  · obtain ⟨j',n,_,_,_,par,_,_,_,_⟩ := pc
    exact (second_successor_has_no_parent P diagram scheduled zv si sj jZ k j' n par).elim

theorem first_value_eq {P : RawPlan M} {L C E Q Y z i g h d D U f t : M.obj}
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (za : M.mem z P.a) (ia : M.mem i P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i)
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (tag : BinaryRankTags C E z g h)
    (dx : M.mem D P.X) (ux : M.mem U P.X)
    (fD : FirstRoster M.omega C z i g h d D f) (tU : FirstRoster M.omega C z i g h d U t)
    (k l : N M) :
    IU4102.rel E i (read M f k.v) (read M t l.v) ↔ FirstValue z i D k = FirstValue z i U l :=
  (first_mask_payload_exact tw lad ha za ia zv si tag fD tU
    (legal_read_old fD.1 k.ok) (legal_read_old tU.1 l.ok)).trans
    (selected_letter_set_exact hy za zv dx ux).symm

theorem selected_first_match {w C E z i D U f t V W : M.obj}
    (fD : RankedRoster w C i f) (tU : RankedRoster w C i t) (hw : w = M.omega)
    (subV : IU4102.sub V w)
    (eq : ∀ k l : N M, IU4102.rel E i (read M f k.v) (read M t l.v) ↔
      FirstValue z i D k = FirstValue z i U l) :
    SelectedMatch E i V W f t ↔ M.sub (SelectedFirst z i D V) (SelectedFirst z i U W) := by
  subst w
  constructor
  · intro h x hx
    obtain ⟨k,km,rfl⟩ := (selected_first_read _ _ _ _ _).mp hx
    have kf := legal_read_old fD k.ok
    obtain ⟨l,y,lW,ty,rel⟩ := h _ _ km kf
    let l' : N M := ⟨l,(IU4103.typed tU ty).1⟩
    have e := (eq k l').mp ((read_old tU ty).symm ▸ rel)
    exact (selected_first_read _ _ _ _ _).mpr ⟨l',lW,e⟩
  · intro h k x kV kx
    let k' : N M := ⟨k,subV k kV⟩
    have v : M.mem (FirstValue z i D k') (SelectedFirst z i D V) :=
      (selected_first_read _ _ _ _ _).mpr ⟨k',kV,rfl⟩
    obtain ⟨l,lW,r⟩ := (selected_first_read _ _ _ _ _).mp (h _ v)
    exact ⟨l.v,_,lW,legal_read_old tU l.ok,(read_old fD kx) ▸ ((eq k' l).mpr r)⟩

theorem second_value_eq {P : RawPlan M} {L C E Q z i j g h d D U f t prev prev' k l x y : M.obj}
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (ia : M.mem i P.a) (ja : M.mem j P.a) (sj : IU4102.succ i j)
    (tag : BinaryRankTags C E i g h)
    (fD : SecondRoster M.omega C i j g h d D prev f)
    (tU : SecondRoster M.omega C i j g h d U prev' t)
    (eq : ∀ k l : N M, IU4102.rel E i (read M prev k.v) (read M prev' l.v) ↔
      FirstValue z i D k = FirstValue z i U l)
    (kx : IU4102.val f k x) (ly : IU4102.val t l y) :
    IU4102.rel E j x y ↔ SelectedFirst z i D (read M (read M D j) k) =
      SelectedFirst z i U (read M (read M U j) l) := by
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
  have r := selected_first_match (W:=read M (read M U j) l) fD.2.1 tU.2.1 rfl sw eq
  have s := selected_first_match (W:=read M (read M D j) k) tU.2.1 fD.2.1 rfl tw'
    (fun k l => ⟨fun u => ((eq l k).mp (sym _ _ u)).symm,
      fun u => sym _ _ ((eq l k).mpr u.symm)⟩)
  refine (successorRosterKernel P.H tw (.inl ja) sj hx.1 hy.1).trans ⟨?_,?_⟩
  · rintro ⟨u,v⟩
    have ru := r.mp (p.mp u).1
    have sv := s.mp (q.mp v).1
    exact M.ext _ _ fun x => ⟨ru x,sv x⟩
  · intro h
    exact ⟨p.mpr ⟨r.mpr (fun x hx => h ▸ hx),mN⟩,q.mpr ⟨s.mpr (fun x hx => h.symm ▸ hx),sym _ _ mN⟩⟩

def SameNestedMaskFamily (z i j D U : M.obj) :=
  (∀ S, ActualMaskAt j D S → ∃ T, ActualMaskAt j U T ∧ SelectedFirst z i D S = SelectedFirst z i U T) ∧
  (∀ T, ActualMaskAt j U T → ∃ S, ActualMaskAt j D S ∧ SelectedFirst z i U T = SelectedFirst z i D S)

theorem actual_nested_families {P : RawPlan M}
    {L C E Q W T A G K M' B F' S Y p z i j D U : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a) (zv : IU4102.void z)
    (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (dx : M.mem D P.X) (ux : M.mem U P.X) :
    EvaluatedMatch B E j D U ↔ SameNestedMaskFamily z i j D U := by
  have zz := IU4103.emptyEq P.H zv M.empty_spec
  subst z
  let b := diagram.toFixedBank
  let hw := b.toFixedHardware
  obtain ⟨g,vg⟩ := IU4103.total hw.first (.inl za)
  obtain ⟨h,vh⟩ := IU4103.total hw.second (.inl za)
  obtain ⟨d,vd⟩ := IU4103.total hw.defaults (.inl za)
  obtain ⟨g',vg'⟩ := IU4103.total hw.first (.inl ia)
  obtain ⟨h',vh'⟩ := IU4103.total hw.second (.inl ia)
  obtain ⟨d',vd'⟩ := IU4103.total hw.defaults (.inl ia)
  obtain ⟨Y',ey⟩ := IU4101.rowSet tw.1 (.inl za)
  have hy (x : M.obj) := (ey x).trans (IU4101TargetRows.zeroRow M tw (.inl za) x)
  have side {x y J J' f f' prev prev' : M.obj} (xX : M.mem x P.X) (yX : M.mem y P.X)
      (jx : IU4102.val B x J) (jy : IU4102.val B y J')
      (pv : IU4102.val J i prev) (pv' : IU4102.val J' i prev')
      (fx : IU4102.val J j f) (fy : IU4102.val J' j f') :
      IU4102.hit E j f f' ↔ ∀ S, ActualMaskAt j x S →
        ∃ T, ActualMaskAt j y T ∧ SelectedFirst M.empty i x S = SelectedFirst M.empty i y T := by
    have a := designated_first_roster P diagram scheduled za ia zv si vg vh vd jx pv
    have b' := designated_first_roster P diagram scheduled za ia zv si vg vh vd jy pv'
    have c := actual_second_roster P diagram scheduled ia ja zv si sj vg' vh' vd' jx pv fx
    have d := actual_second_roster P diagram scheduled ia ja zv si sj vg' vh' vd' jy pv' fy
    have eq := first_value_eq tw lad ha za ia zv si hy (hw.tags _ _ _ vg vh) xX yX a b'
    have top {k l x y : M.obj} (kf : IU4102.val f k x) (lf : IU4102.val f' l y) :=
      second_value_eq tw lad ha ia ja sj (hw.tags _ _ _ vg' vh') c d eq kf lf
    constructor
    · rintro hit m ⟨k,rfl⟩
      have kf := legal_read_old c.1 k.ok
      obtain ⟨l,u,lu,rel⟩ := hit _ _ kf
      let n : N M := ⟨l,(IU4103.typed d.1 lu).1⟩
      exact ⟨_,⟨n,rfl⟩,(top kf lu).mp rel⟩
    · intro side k a ka
      let n : N M := ⟨k,(IU4103.typed c.1 ka).1⟩
      obtain ⟨m,⟨l,rfl⟩,same⟩ := side _ ⟨n,rfl⟩
      have lj := legal_read_old d.1 l.ok
      exact ⟨_,_,lj,(top ka lj).mpr same⟩
  constructor
  · rintro ⟨J,K',f,t,jx,jy,jf,kt,l,r⟩
    obtain ⟨a,pa⟩ := IU4103.total ((b.eval _ _).mp jx).2.1 ia
    obtain ⟨b',pb⟩ := IU4103.total ((b.eval _ _).mp jy).2.1 ia
    exact ⟨(side dx ux jx jy pa pb jf kt).mp l,(side ux dx jy jx pb pa kt jf).mp r⟩
  · rintro ⟨l,r⟩
    obtain ⟨J,jx⟩ := IU4103.total b.family dx
    obtain ⟨K',jy⟩ := IU4103.total b.family ux
    obtain ⟨a,pa⟩ := IU4103.total ((b.eval _ _).mp jx).2.1 ia
    obtain ⟨b',pb⟩ := IU4103.total ((b.eval _ _).mp jy).2.1 ia
    obtain ⟨f,jf⟩ := IU4103.total ((b.eval _ _).mp jx).2.1 ja
    obtain ⟨t,kt⟩ := IU4103.total ((b.eval _ _).mp jy).2.1 ja
    exact ⟨J,K',f,t,jx,jy,jf,kt,(side dx ux jx jy pa pb jf kt).mpr l,
      (side ux dx jy jx pb pa kt jf).mpr r⟩

theorem exact_third_prefix {P : RawPlan M}
    {L C E Q W T A G K M' B F' S Y p z i j a₃ D U : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a) (zv : IU4102.void z)
    (si : IU4102.succ z i) (sj : IU4102.succ i j) (s₃ : IU4102.succ j a₃)
    (dx : M.mem D P.X) (ux : M.mem U P.X) :
    IU4102.meet S a₃ D U ↔ SameRoster z D U ∧ SameMaskFamily z i D U ∧ SameNestedMaskFamily z i j D U := by
  have p₂ := exact_second_prefix diagram scheduled tw lad ha za ia zv si sj dx ux
  have q : IU4102.rel S j D U ↔ SameNestedMaskFamily z i j D U :=
    (diagram.atRank _ _ _ ja).trans ((and_iff_right dx).trans ((and_iff_right ux).trans
      (actual_nested_families diagram scheduled tw lad ha za ia ja zv si sj dx ux)))
  constructor
  · intro h
    obtain ⟨a,b⟩ := p₂.mp (fun k kj => h k ((s₃ k).mpr (.inl kj)))
    exact ⟨a,b,q.mp (h j ((s₃ j).mpr (.inr rfl)))⟩
  · rintro ⟨a,b,c⟩ k kh
    rcases (s₃ k).mp kh with kj|rfl
    · exact (p₂.mpr ⟨a,b⟩) k kj
    · exact q.mpr c

end IU4101ThirdPrefixReadout
