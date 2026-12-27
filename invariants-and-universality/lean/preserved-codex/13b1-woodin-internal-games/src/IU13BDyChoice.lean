import IU13BDyCount

/-! For any internal right inverse, an open preimage differs from an open by countably many points. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}
variable {K W A C H P Q V U E Y Z : M.obj}

theorem widen (m : Cont M Y T I r f) (sp : Subspace M I t r) (s : M.sub I Z) :
    Cont M Y T Z t f := by
  refine ⟨⟨m.1.1,fun _ k => ⟨s _ (m.1.2 _ k).1,(m.1.2 _ k).2⟩⟩,?_⟩
  intro V hv
  obtain ⟨U,u',p'⟩ := sub_part sp hv
  obtain ⟨W,w,e⟩ := m.2 _ u'
  exact ⟨W,w,fun _ => (e _).trans (and_congr_right fun m' => (p' _).trans
    ⟨And.right,fun n => ⟨(m.1.2 _ m').1,n⟩⟩)⟩

theorem right_open (e : Expansion L I J F f) (top : ∀ U, M.mem U t ↔ L.Open U)
    (sp : Subspace M I t r) (b' : Generated M I r B)
    (ct : ∀ U, M.mem U T ↔ CantorOpen M U)
    (m : M.Map g I (M.power M.omega)) (right : ∀ y, M.mem y I → M.app f (M.app g y) = y) :
    Cont M I B (M.power M.omega) T g := by
  have l := e.setup.valid
  have sub : M.sub I L.X := fun _ h => ((e.segment _).mp h).1
  refine ⟨m,?_⟩
  intro V hv
  obtain ⟨K,w⟩ := difference (M := M) (M.power M.omega) V
  have cl : Closed M (M.power M.omega) T K := by
    refine ⟨fun _ h => ((w _).mp h).1,V,hv,?_⟩
    intro x
    rw [w]
    exact ⟨fun h => ⟨((ct _).mp hv).1 _ h,fun n => n.2 h⟩,
      fun h => Classical.byContradiction fun n => h.2 ⟨h.1,n⟩⟩
  obtain ⟨D,d⟩ := image e.map cl.1
  have si : M.sub D I := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (d _).mp hy
    exact (e.map.2 _ (cl.1 _ hx)).1
  have k := image_closed l top ct (widen (continuous e top sp ct) sp sub) cl d
  obtain ⟨U,u',v'⟩ := (relative_closed sp k sub si).2
  obtain ⟨W,h⟩ := pre_set m V
  obtain ⟨A,a'⟩ := Intervals.part (M := M) W D
  obtain ⟨E,sm,es⟩ := eventual_set M
  have aa : M.sub A I := fun _ n => si _ ((a' _).mp n).2
  have ig (y) (hy : M.mem y A) : M.mem (M.app g y) E := by
    obtain ⟨p',q'⟩ := (a' y).mp hy
    obtain ⟨i,m'⟩ := (h _).mp p'
    obtain ⟨x,hx,z⟩ := (d _).mp q'
    have n := (m.2 _ i).1
    refine (es _).mpr ⟨n,?_⟩
    rcases fibers e (cl.1 _ hx) n (z.trans (right _ i).symm) with eq|z'
    · exact (((w _).mp hx).2 (eq.symm ▸ m')).elim
    · exact z'.2
  have bound : M.AtMost A M.omega := by
    obtain ⟨R,r'⟩ := M.relate A E (M.env g) (fun a => M.atPair (a 2) (a 0) (a 1)) (by int16410)
    change M.Rel A E R (M.atPair g) at r'
    refine ZFCModel.trans (disjoint_codes r' (fun _ a => ⟨_,ig _ a,(m.2 _ (aa _ a)).2⟩) ?_) sm
    intro x y z hx hy _ p' q'
    rw [←right _ (aa _ hx),←right _ (aa _ hy),map_at m p',map_at m q']
  have bA := small_borel l top sp b' sub aa bound
  obtain ⟨Z,z,j'⟩ := sum_borel b'.sigma (b'.opens _ u') bA
  refine ⟨Z,z,fun y => (j' _).trans ?_⟩
  rw [v',a',h]
  constructor
  · rintro (⟨i,n⟩|⟨k',_⟩)
    · exact ⟨i,Classical.byContradiction fun no =>
        n ((d _).mpr ⟨_,(w _).mpr ⟨(m.2 _ i).1,no⟩,right _ i⟩)⟩
    · exact k'
  · intro y'
    exact (Classical.em (M.mem y D)).elim (fun n => .inr ⟨y',n⟩) (fun n => .inl ⟨y'.1,n⟩)

theorem self_generated (s : SigmaOn M I B) : Generated M I B B :=
  ⟨s,fun _ m => m,fun _ _ k => k⟩

theorem borel_choice (e : Section L I J F f g) (top : ∀ U, M.mem U t ↔ L.Open U)
    (sp : Subspace M I t r) (b' : Generated M I r B)
    (ct : ∀ U, M.mem U T ↔ CantorOpen M U) (c' : Generated M (M.power M.omega) T C) :
    Cont M I B (M.power M.omega) C g :=
  ⟨e.map,fun _ h => pull (self_generated b'.sigma) c' (right_open e.exp top sp b' ct e.map e.right) h⟩

end IU13B.ModelBT.Line.Dyad
