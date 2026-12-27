import IU4101ZeroPrefix

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology
open IU4101ZeroPrefix IU4102.Native IU4101ChartLift Classical
noncomputable section
namespace IU4101SuccessorPrefix
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 14000000
set_option maxRecDepth 9000
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem first_successor_not_scheduled {w a z i : M.obj}
    (H : IU4102.ZF M.obj) (hw : IU4102.omega w) (zv : IU4102.void z)
    (si : IU4102.succ z i) :
    ¬ TripleRank w a z i := by
  rintro ⟨t,b,f,n,_,_,_,nw,nz,run,fi⟩
  rcases IU4103.natCases H hw n nw with nv|⟨k,kw,kn⟩
  · exact (nz (IU4103.emptyEq H nv zv)).elim
  · obtain ⟨x,kx⟩ := IU4103.total run.1 kw
    obtain ⟨p,q,_,pq,qi⟩ := run.2.2 k n x i kn kx fi
    have ez := IU4101.succUniq H qi si
    subst q
    exact zv p ((pq p).mpr (.inr rfl))

theorem first_successor_has_no_parent (P : RawPlan M)
    {L C E Q W T A G K M' B F' S Y p z i Z : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (zv : IU4102.void z) (si : IU4102.succ z i) (iz : IU4102.val T i Z) :
    ∀ k r m, ¬ ParentCoord Z k r m := by
  intro k r m v
  obtain ⟨n,s,t,u,e,g,⟨l,_,_,_,_,ni,_⟩,_,_,_,_,_⟩ :=
    (diagram.toFixedBank.toFixedHardware.parents i Z k r m iz).mp v
  exact first_successor_not_scheduled P.H P.hw zv si (scheduled l n i ni)

theorem actual_successor_eval_read (P : RawPlan M)
    {L C W T A G K M' D J z i f : M.obj}
    (e : RawEvaluation M.omega C P.a L W A G K M' T D J)
    (ia : M.mem i P.a) (si : IU4102.succ z i) (v : IU4102.val J i f) :
    ∃ R, IU4103.past J i R ∧ RankedRoster M.omega C i f ∧ RawSuccessorAt M.omega C A G K M' T D i z R f := by
  obtain ⟨R,pr,typed,s⟩ := e.2 _ _ ia v
  refine ⟨R,pr,typed,?_⟩
  rcases s with ⟨rfl,_⟩|⟨_,⟨h,_⟩|⟨j,sj,t⟩|⟨h,_⟩⟩
  · exact (IU4101.irref P.H _ ia).elim
  · exact (h z ((si z).mpr (.inr rfl))).elim
  · exact (IU4101.succUniq P.H sj si) ▸ t
  · exact (h.2 ⟨z,si⟩).elim


def SelectedRange (z D S x : M.obj) :=
  ∃ k : N M, M.mem k.v S ∧ x = read M (read M D z) k.v

def ActualMaskAt (i D S : M.obj) :=
  ∃ k : N M, S = read M (read M D i) k.v

def SameMaskFamily (z i D U : M.obj) :=
  (∀ S, ActualMaskAt i D S →
    ∃ T, ActualMaskAt i U T ∧ ∀ x, SelectedRange z D S x ↔ SelectedRange z U T x) ∧
  (∀ T, ActualMaskAt i U T →
    ∃ S, ActualMaskAt i D S ∧ ∀ x, SelectedRange z U T x ↔ SelectedRange z D S x)

theorem selected_match_zero_iff {P : RawPlan M} {L C E Q z D U S T : M.obj}
    (tw : IU4102.tower M.omega P.a L C E Q) (za : M.mem z P.a) (zv : IU4102.void z)
    (hD : RankedRoster M.omega C z (read M D z))
    (hU : RankedRoster M.omega C z (read M U z))
    (sS : IU4102.sub S M.omega) :
    SelectedMatch E z S T (read M D z) (read M U z) ↔
      ∀ x, SelectedRange z D S x → SelectedRange z U T x := by
  constructor
  · rintro h x ⟨k,kS,rfl⟩
    have v := legal_read_old hD k.ok
    obtain ⟨j,y,jT,jy,r⟩ := h _ _ kS v
    have jy' := IU4103.typed hU jy
    exact ⟨⟨j,jy'.1⟩,jT,
      ((zero_row_equality tw za zv (IU4103.typed hD v).2 jy'.2).mp r).trans (read_old hU jy).symm⟩
  · intro h k x kS kx
    let n : N M := ⟨k,sS k kS⟩
    obtain ⟨j,jT,e⟩ := h x ⟨n,kS,(read_old hD kx).symm⟩
    have jy := legal_read_old hU j.ok
    exact ⟨j.v,_,jT,jy,
      (zero_row_equality tw za zv (IU4103.typed hD kx).2 (IU4103.typed hU jy).2).mpr e⟩

def FirstRoster (w C z i g h d D f : M.obj) :=
  RankedRoster w C i f ∧ RankedRoster w C z (read M D z) ∧
  IU4102.graph (read M D i) (IU4102.el w) (fun S => IU4102.sub S w) ∧
  ∀ k x, IU4102.val f k x → ∃ m, ParentMarker g h d none m ∧
    PaddedOutput w C z (read M (read M D i) k) (read M D z) g m x

theorem designated_first_roster (P : RawPlan M)
    {L C E Q W T A G K M' B F' S Y p z i g h d D J f : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (za : M.mem z P.a) (ia : M.mem i P.a) (zv : IU4102.void z) (si : IU4102.succ z i)
    (vg : IU4102.val G z g) (vh : IU4102.val K z h) (vd : IU4102.val A z d)
    (vj : IU4102.val B D J) (vf : IU4102.val J i f) :
    FirstRoster M.omega C z i g h d D f := by
  let b := diagram.toFixedBank
  let hw := b.toFixedHardware
  obtain ⟨dx,e⟩ := (b.eval _ _).mp vj
  have raw := (b.raw D).mp dx
  obtain ⟨R,pr,tf,Z,masks,prev,g',h',d',iZ,im,zp,zg,zh,zd,addr⟩ :=
    actual_successor_eval_read P e ia si vf
  have mg := raw.successor i z masks im si
  have em := read_old raw.family im
  subst masks
  have vp := ((IU4103.valPast pr).mp zp).2
  have ep := read_old raw.family (zero_eval_read e za zv vp)
  subst prev
  have eg := IU4103.unique hw.first zg vg
  have eh := IU4103.unique hw.second zh vh
  have ed := IU4103.unique hw.defaults zd vd
  subst g' h' d'
  refine ⟨tf,(e.2 _ _ za vp).choose_spec.2.1,mg,fun k x kx => ?_⟩
  obtain ⟨U,m,ku,s,pu⟩ := ((addr.2 _ _).mp kx).2
  have em := read_old mg ku
  subst U
  refine ⟨m,?_,pu⟩
  rcases s with ⟨_,root⟩|⟨v,pc,_⟩
  · exact root
  · obtain ⟨j,n,_,_,_,par,_,_,_,_⟩ := pc
    exact (first_successor_has_no_parent P diagram scheduled zv si iZ k j n par).elim


theorem first_mask_payload_exact {P : RawPlan M} {L C E Q z i g h d D U f t k l x y : M.obj}
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (za : M.mem z P.a) (ia : M.mem i P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i)
    (tag : BinaryRankTags C E z g h)
    (fD : FirstRoster M.omega C z i g h d D f)
    (tU : FirstRoster M.omega C z i g h d U t)
    (kx : IU4102.val f k x) (ly : IU4102.val t l y) :
    IU4102.rel E i x y ↔ ∀ v,
      SelectedRange z D (read M (read M D i) k) v ↔
      SelectedRange z U (read M (read M U i) l) v := by
  obtain ⟨m,hm,hx⟩ := fD.2.2.2 _ _ kx
  obtain ⟨n,hn,hy⟩ := tU.2.2.2 _ _ ly
  have sym := (IU4101.towerEquiv P.H tw lad ha (.inl za)).2.1
  have refl := (IU4101.towerEquiv P.H tw lad ha (.inl za)).1
  have mN := (parentMarkerEq tag refl sym hm hn).mpr trivial
  have h1 := (IU4103.typed fD.1 kx).1
  have h2 := (IU4103.typed tU.1 ly).1
  have sw := (IU4103.typed fD.2.2.1 (legal_read_old fD.2.2.1 h1)).2
  have tw' := (IU4103.typed tU.2.2.1 (legal_read_old tU.2.2.1 h2)).2
  have p := paddedMarkerHit P.hw sw tw' tag.first fD.2.1 tU.2.1 sym tag.firstEq
    (fun _ _ v => markerApart tag v hm) (fun _ _ v => markerApart tag v hn) hx.2 hy.2
  have q := paddedMarkerHit P.hw tw' sw tag.first tU.2.1 fD.2.1 sym tag.firstEq
    (fun _ _ v => markerApart tag v hn) (fun _ _ v => markerApart tag v hm) hy.2 hx.2
  refine (successorRosterKernel P.H tw (.inl ia) si hx.1 hy.1).trans ⟨?_,?_⟩
  · rintro ⟨u,v⟩ t
    exact ⟨(selected_match_zero_iff tw za zv fD.2.1 tU.2.1 sw).mp (p.mp u).1 t,
      (selected_match_zero_iff tw za zv tU.2.1 fD.2.1 tw').mp (q.mp v).1 t⟩
  · intro h
    exact ⟨p.mpr ⟨(selected_match_zero_iff tw za zv fD.2.1 tU.2.1 sw).mpr (fun t => (h t).mp),mN⟩,
      q.mpr ⟨(selected_match_zero_iff tw za zv tU.2.1 fD.2.1 tw').mpr (fun t => (h t).mpr),sym _ _ mN⟩⟩

theorem first_families_exact {P : RawPlan M}
    {L C E Q W T A G K M' B F' S Y p z i D U : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (za : M.mem z P.a) (ia : M.mem i P.a) (zv : IU4102.void z) (si : IU4102.succ z i)
    (dx : M.mem D P.X) (ux : M.mem U P.X) :
    EvaluatedMatch B E i D U ↔ SameMaskFamily z i D U := by
  let b := diagram.toFixedBank
  let hw := b.toFixedHardware
  obtain ⟨g,vg⟩ := IU4103.total hw.first (.inl za)
  obtain ⟨h,vh⟩ := IU4103.total hw.second (.inl za)
  obtain ⟨d,vd⟩ := IU4103.total hw.defaults (.inl za)
  let tg := hw.tags _ _ _ vg vh
  have roster {x J f : M.obj} (vJ : IU4102.val B x J) (vf : IU4102.val J i f) :=
    designated_first_roster P diagram scheduled za ia zv si vg vh vd vJ vf
  have side {x y f t : M.obj} (fx : FirstRoster M.omega C z i g h d x f)
      (ty : FirstRoster M.omega C z i g h d y t) :
      IU4102.hit E i f t ↔ (∀ S, ActualMaskAt i x S →
        ∃ T, ActualMaskAt i y T ∧ ∀ v, SelectedRange z x S v ↔ SelectedRange z y T v) := by
    constructor
    · rintro hit m ⟨k,rfl⟩
      have lk := legal_read_old fx.1 k.ok
      obtain ⟨j,u,jv,rel⟩ := hit _ _ lk
      let n : N M := ⟨j,(IU4103.typed ty.1 jv).1⟩
      exact ⟨_,⟨n,rfl⟩,(first_mask_payload_exact tw lad ha za ia zv si tg fx ty lk jv).mp rel⟩
    · intro mt k u ku
      let j : N M := ⟨k,(IU4103.typed fx.1 ku).1⟩
      obtain ⟨m,⟨l,rfl⟩,same⟩ := mt _ ⟨j,rfl⟩
      have lv := legal_read_old ty.1 l.ok
      exact ⟨_,_,lv,(first_mask_payload_exact tw lad ha za ia zv si tg fx ty ku lv).mpr same⟩
  constructor
  · rintro ⟨J,K',f,t,j,k,jf,kt,l,r⟩
    exact ⟨(side (roster j jf) (roster k kt)).mp l,(side (roster k kt) (roster j jf)).mp r⟩
  · rintro ⟨l,r⟩
    obtain ⟨J,dj⟩ := IU4103.total b.family dx
    obtain ⟨K',uk⟩ := IU4103.total b.family ux
    obtain ⟨f,jf⟩ := IU4103.total ((b.eval _ _).mp dj).2.1 ia
    obtain ⟨t,kt⟩ := IU4103.total ((b.eval _ _).mp uk).2.1 ia
    exact ⟨J,K',f,t,dj,uk,jf,kt,(side (roster dj jf) (roster uk kt)).mpr l,
      (side (roster uk kt) (roster dj jf)).mpr r⟩


/-- This is the exact next cut of the genuine designated physical
    diagram, not a new presentation. At rank one there are no ladder
    parents. Its semantic values are exactly the family of sets of
    bottom values selected by actual masks, regardless of duplicates. -/
theorem exact_second_prefix {P : RawPlan M}
    {L C E Q W T A G K M' B F' S Y p z i j D U : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (za : M.mem z P.a) (ia : M.mem i P.a) (zv : IU4102.void z)
    (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (dx : M.mem D P.X) (ux : M.mem U P.X) :
    IU4102.meet S j D U ↔ SameRoster z D U ∧ SameMaskFamily z i D U := by
  have ii : M.mem i j := (sj i).mpr (.inr rfl)
  let b := diagram.toFixedBank
  have eq0 := meet_zero_iff_roster tw za zv si b.family
    (fun x J v => ((b.eval x J).mp v).2) diagram.atRank dx ux
  have eq1 : IU4102.rel S i D U ↔ SameMaskFamily z i D U :=
    (diagram.atRank _ _ _ ia).trans ((and_iff_right dx).trans ((and_iff_right ux).trans
      (first_families_exact diagram scheduled tw lad ha za ia zv si dx ux)))
  refine ⟨fun h => ⟨eq0.mp (fun k ki => h k ((sj k).mpr (.inl ki))),eq1.mp (h i ii)⟩,?_⟩
  rintro ⟨a,b'⟩ k kj
  rcases (sj k).mp kj with ki|rfl
  · exact eq0.mpr a k ki
  · exact eq1.mpr b'

end IU4101SuccessorPrefix
