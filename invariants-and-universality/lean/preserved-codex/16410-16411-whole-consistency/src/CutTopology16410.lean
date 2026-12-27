import SeparatedCuts16410
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option maxRecDepth 15000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {G H : GroupCode M}
variable {Q d e u v w x y z : M.obj}

def OpenCut (G : GroupCode M) (d V : M.obj) : Prop :=
  ∀ x, M.mem x V → ∃ q : Radius M, ∀ y, M.mem y G.carrier → q.small d x y → M.mem y V

theorem cut_opens (G : GroupCode M) (d : M.obj) :
    ∃ t, ∀ V, M.mem V t ↔ M.sub V G.carrier ∧ OpenCut G d V := by
  obtain ⟨t,h⟩ := M.cut (M.power G.carrier)
    (push G.carrier (push d (push M.omega (M.env M.empty))))
    (fun s => ∀ x, M.mem x (s 0) → ∃ i j, IsRadius M (s 3) (s 4) i j ∧
      ∀ y, M.mem y (s 1) → CutTest M (s 2) x y i j → M.mem y (s 0))
    (by unfold IsRadius CutTest; sets16410)
  change ∀ V, M.mem V t ↔ M.mem V (M.power G.carrier) ∧
    ∀ x, M.mem x V → ∃ i j, IsRadius M M.omega M.empty i j ∧
      ∀ y, M.mem y G.carrier → CutTest M d x y i j → M.mem y V at h
  refine ⟨t,fun V => ?_⟩
  rw [h,M.laws.power_spec]
  constructor
  · rintro ⟨s,r⟩
    refine ⟨s,fun x hx => ?_⟩
    obtain ⟨_,_,a,k⟩ := r x hx
    exact ⟨actual_radius a,fun y hy b => k y hy ((cut_test_iff (actual_radius a) _ _ _).mpr b)⟩
  rintro ⟨s,r⟩
  refine ⟨s,fun x hx => ?_⟩
  obtain ⟨q,k⟩ := r x hx
  exact ⟨_,_,radius_valid q,fun y hy b => k y hy ((cut_test_iff q _ _ _).mp b)⟩

variable {t : M.obj}

theorem cut_ball (D : MetricCuts G d)
    (T : ∀ V, M.mem V t ↔ M.sub V G.carrier ∧ OpenCut G d V)
    (hx : M.mem x G.carrier) (q : Radius M) :
    ∃ V, M.mem V t ∧ M.mem x V ∧ ∀ y, M.mem y V ↔ M.mem y G.carrier ∧ q.small d x y := by
  obtain ⟨V,h⟩ := M.cut G.carrier (push d (push x (push q.num (M.env q.den))))
    (fun s => CutTest M (s 1) (s 2) (s 0) (s 3) (s 4)) (dCutTest M 1 2 0 3 4)
  have r (y) : M.mem y V ↔ M.mem y G.carrier ∧ q.small d x y := (h _).trans
    ⟨fun ⟨a,b⟩ => ⟨a,(cut_test_iff q _ _ _).mp b⟩,fun ⟨a,b⟩ => ⟨a,(cut_test_iff q _ _ _).mpr b⟩⟩
  refine ⟨V,(T _).mpr ⟨fun _ a => ((r _).mp a).1,?_⟩,(r _).mpr ⟨hx,D.diag _ hx _⟩,r⟩
  intro y hy
  obtain ⟨ym,p⟩ := (r _).mp hy
  obtain ⟨a,l,n,b⟩ := D.rounded _ _ hx ym q p
  obtain ⟨s,c,m,j⟩ := radius_positive_slack q a l n
  exact ⟨s,fun z hz hit => (r _).mpr ⟨hz,D.upper _ _ hx hz _ _ j
    (D.triangle _ _ _ hx ym hz _ _ _ m b hit)⟩⟩

theorem cut_topology (D : MetricCuts G d)
    (T : ∀ V, M.mem V t ↔ M.sub V G.carrier ∧ OpenCut G d V) : GroupTopology G t := by
  have sub {V} (h : M.mem V t) := ((T _).mp h).1
  have op {V} (h : M.mem V t) := ((T _).mp h).2
  refine ⟨fun _ h => sub h,(T _).mpr ⟨fun _ h => (M.laws.empty_spec _ h).elim,
    fun _ h => (M.laws.empty_spec _ h).elim⟩,
    (T _).mpr ⟨fun _ h => h,fun _ _ => ⟨twoRadius M,fun _ h _ => h⟩⟩,?_,?_,?_,?_⟩
  · intro F hF
    apply (T _).mpr
    constructor
    · intro x hx
      obtain ⟨U,u,k⟩ := (M.laws.union_spec _ _).mp hx
      exact sub (hF _ u) x k
    intro x hx
    obtain ⟨U,u,k⟩ := (M.laws.union_spec _ _).mp hx
    obtain ⟨q,r⟩ := op (hF _ u) x k
    exact ⟨q,fun y hy s => (M.laws.union_spec _ _).mpr ⟨_,u,r y hy s⟩⟩
  · intro U V W a b p
    refine (T _).mpr ⟨fun _ h => sub a _ ((p _).mp h).1,?_⟩
    intro x hx
    obtain ⟨u,v⟩ := (p _).mp hx
    obtain ⟨q,k⟩ := op a _ u
    obtain ⟨r,h⟩ := op b _ v
    obtain ⟨s,sq,sr⟩ := rmin q r
    have m := sub a _ u
    exact ⟨s,fun y hy c => (p _).mpr ⟨k _ hy (D.upper _ _ m hy _ _ sq c),
      h _ hy (D.upper _ _ m hy _ _ sr c)⟩⟩
  · intro x y hx hy U a m
    obtain ⟨q,k⟩ := op a _ m
    obtain ⟨t,s,sum,le⟩ := tiny q
    obtain ⟨V,v,vx,p⟩ := cut_ball D T hx t
    obtain ⟨W,w,wy,r⟩ := cut_ball D T hy t
    refine ⟨V,W,v,w,vx,wy,?_⟩
    intro u z hu hz
    obtain ⟨i,j⟩ := (p _).mp hu
    obtain ⟨l,n⟩ := (r _).mp hz
    exact k _ (product_mem G i l) (mul_control D hx hy i l sum le j n)
  intro x hx U a m
  obtain ⟨q,k⟩ := op a _ m
  obtain ⟨V,v,vx,p⟩ := cut_ball D T hx q
  refine ⟨V,v,vx,?_⟩
  intro y hy
  obtain ⟨i,j⟩ := (p _).mp hy
  exact k _ (G.unary.2 _ i).1 (inv_control D hx i j)

end IU16410.DouchaMixed
