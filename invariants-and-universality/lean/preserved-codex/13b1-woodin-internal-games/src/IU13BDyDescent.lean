import IU13BDyCompact

/-! A fiber-respecting continuous trace on a closed tape set descends and extends on the unit interval. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}
variable {K W A C H P Q V U E Y Z : M.obj}

theorem remove_open (ct : ∀ U, M.mem U T ↔ CantorOpen M U)
    (k : Closed M (M.power M.omega) T K) (sp : Subspace M K T R)
    (h : M.mem U R) : ∃ C, Closed M (M.power M.omega) T C ∧
      ∀ x, M.mem x C ↔ M.mem x K ∧ ¬M.mem x U := by
  obtain ⟨A,a',n⟩ := k.2
  obtain ⟨V,v',j'⟩ := (sp _).mp h
  obtain ⟨C,c'⟩ := difference (M := M) K U
  obtain ⟨W,w⟩ := difference (M := M) (M.power M.omega) C
  refine ⟨C,⟨fun _ g' => k.1 _ ((c' _).mp g').1,W,(ct _).mpr
    ⟨fun _ p' => ((w _).mp p').1,?_⟩,w⟩,c'⟩
  intro x mx
  obtain ⟨rx,nx⟩ := (w _).mp mx
  by_cases kx : M.mem x K
  · have vx := ((j' _).mp (Classical.byContradiction fun no => nx ((c' _).mpr ⟨kx,no⟩))).2
    obtain ⟨i,hi,g'⟩ := ((ct _).mp v').2 _ vx
    refine ⟨i,hi,fun y ry z => (w _).mpr ⟨ry,?_⟩⟩
    intro m
    obtain ⟨ky,bad⟩ := (c' _).mp m
    exact bad ((j' _).mpr ⟨ky,g' y ry z⟩)
  obtain ⟨i,hi,g'⟩ := ((ct _).mp a').2 _ ((n _).mpr ⟨rx,kx⟩)
  exact ⟨i,hi,fun y ry z => (w _).mpr ⟨ry,fun m =>
    ((n _).mp (g' y ry z)).2 ((c' _).mp m).1⟩⟩

theorem quotient (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (ct : ∀ U, M.mem U T ↔ CantorOpen M U) (sp : Subspace M K T R)
    (k : Closed M (M.power M.omega) T K) (m : Cont M (M.power M.omega) T L.X t f)
    (h : Cont M K R L.X t g) (d : Image M f K D)
    (cap : ∀ x, M.mem x K → M.mem (M.app g x) I)
    (eq : ∀ x y, M.mem x K → M.mem y K → M.app f x = M.app f y → M.app g x = M.app g y) :
    ∃ u, M.Map u D I ∧ Regular L D u ∧ ∀ x, M.mem x K → M.app u (M.app f x) = M.app g x := by
  obtain ⟨Q,q'⟩ := M.relate D I (push K (push f (M.env g))) (fun a =>
    ∃ x, M.mem x (a 2) ∧ M.atPair (a 3) x (a 0) ∧ M.atPair (a 4) x (a 1)) (by int16410)
  change M.Rel D I Q (fun y z => ∃ x, M.mem x K ∧ M.atPair f x y ∧ M.atPair g x z) at q'
  obtain ⟨u,mu,w⟩ := select q' fun y my => by
    obtain ⟨x,kx,rfl⟩ := (d _).mp my
    exact ⟨_,cap x kx,x,kx,(m.1.2 _ (k.1 _ kx)).2,(h.1.2 _ kx).2⟩
  have read (x) (kx : M.mem x K) : M.app u (M.app f x) = M.app g x := by
    obtain ⟨y,ky,f',g'⟩ := w _ ((d _).mpr ⟨x,kx,rfl⟩)
    exact (map_at h.1 g').symm.trans (eq _ _ ky kx (map_at m.1 f'))
  refine ⟨u,mu,?_,read⟩
  intro x hx p q px xq
  obtain ⟨V,v',i'⟩ := int_open l top (less l px).1 (less l xq).2
  obtain ⟨U,u',e⟩ := h.2 _ v'
  obtain ⟨C,c',j'⟩ := remove_open ct k sp u'
  obtain ⟨A,a'⟩ := image m.1 c'.1
  obtain ⟨W,w',n⟩ := (image_closed l top ct m c' a').2
  have nx : ¬ M.mem x A := by
    intro ax
    obtain ⟨z,mz,rfl⟩ := (a' _).mp ax
    obtain ⟨kz,no⟩ := (j' _).mp mz
    rw [read _ kz] at px xq
    exact no ((e _).mpr ⟨kz,(i' _).mpr ⟨(h.1.2 _ kz).1,px,xq⟩⟩)
  have ux := (image_closed l top ct m k d).1 _ hx
  obtain ⟨a,b,_,_,ax,xb,r'⟩ := ((top _).mp w').2 _ ((n _).mpr ⟨ux,nx⟩)
  refine ⟨a,b,ax,xb,?_⟩
  intro y my ay yb
  obtain ⟨z,kz,rfl⟩ := (d _).mp my
  have miss := ((n _).mp (r' _ (less l ay).2 ay yb)).2
  have uz : M.mem z U := Classical.byContradiction fun no =>
    miss ((a' _).mpr ⟨z,(j' _).mpr ⟨kz,no⟩,rfl⟩)
  rw [read _ kz]
  exact ((i' _).mp ((e _).mp uz).2).2

theorem restrict_cont (c' : Cont M I r Y t f) (d : M.sub D I) (h : Subspace M D r Z) :
    ∃ u, Cont M D Z Y t u ∧ ∀ x, M.mem x D → M.app u x = M.app f x := by
  obtain ⟨u,m,z⟩ := Wadge.restrict_map c'.1 d
  have e (x) (hx : M.mem x D) : M.app u x = M.app f x :=
    (map_at c'.1 (z _ (m.2 _ hx).2)).symm
  refine ⟨u,⟨m,?_⟩,e⟩
  intro V hv
  obtain ⟨U,mu,p'⟩ := c'.2 _ hv
  obtain ⟨W,mw,q'⟩ := sub_part h mu
  refine ⟨W,mw,fun x => (q' x).trans (and_congr_right ?_)⟩
  intro hx
  rw [e _ hx,p']
  exact ⟨And.right,fun m' => ⟨d _ hx,m'⟩⟩

theorem descend_extend (e : Expansion L I J F f)
    (top : ∀ U, M.mem U t ↔ L.Open U) (s : Subspace M I t r)
    (ct : ∀ U, M.mem U T ↔ CantorOpen M U) (sp : Subspace M K T R)
    (k : Closed M (M.power M.omega) T K) (h : Cont M K R I r g)
    (eq : ∀ x y, M.mem x K → M.mem y K → M.app f x = M.app f y → M.app g x = M.app g y) :
    ∃ D Z u v, Image M f K D ∧ Closed M L.X t D ∧ Closed M I r D ∧
      Subspace M D r Z ∧ Compact M D Z ∧ Cont M D Z I r u ∧
      (∀ x, M.mem x K → M.app u (M.app f x) = M.app g x) ∧
      Continuous M I r v ∧ ∀ y, M.mem y D → M.app v y = M.app u y := by
  have l := e.setup.valid
  have sub : M.sub I L.X := fun _ n => ((e.segment _).mp n).1
  have m := continuous e top s ct
  have n := widen m s sub
  obtain ⟨D,d⟩ := image m.1 k.1
  have di : M.sub D I := by
    intro y my
    obtain ⟨x,hx,rfl⟩ := (d _).mp my
    exact (m.1.2 _ (k.1 _ hx)).1
  have c := image_closed l top ct n k d
  obtain ⟨Z,_,z,_⟩ := subspace (M := M) D r
  obtain ⟨a,ma,p',q'⟩ := quotient l top ct sp k n (widen h s sub) d (fun _ x' => (h.1.2 _ x').1) eq
  obtain ⟨v,v',read⟩ := extend l top e.segment s c di ma p'
  obtain ⟨u,u',res⟩ := restrict_cont (show Cont M I r I r v from v') di z
  refine ⟨D,Z,u,v,d,c,relative_closed s c sub di,z,compact_image ct m k d z,u',?_,v',
    fun _ y' => (res _ y').symm⟩
  intro x mx
  have y := (d _).mpr ⟨x,mx,rfl⟩
  rw [res _ y,read _ y,q' _ mx]

end IU13B.ModelBT.Line.Dyad
