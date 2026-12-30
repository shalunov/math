import RelayInclusionFiniteTuplesNative
import StemLift
import IU13B1Elementary

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode

namespace IU13B2.Dyadic.InternalTree.Loom

theorem actual_inclusion_tuple {V M : ZFCModel.{0}} {n X : V.obj} {s : M.obj}
    (e : Inclusion V M) (nw : V.mem n V.omega) (sm : M.Map s (e.j n) (e.j X)) :
    ∃ a, V.Map a n X ∧ e.j a = s := by
  obtain ⟨U,cu⟩ := V.map_space n X
  obtain ⟨a,au,eq⟩ := (e.members _ _).mp ((actual_inclusion_codes e nw cu _).mpr sm)
  exact ⟨a,(cu _).mp au,eq⟩

/-- A graph on the range of an old finite tuple is recovered by pairing
its original entries with the tuple of their values. Repeated entries
of the domain tuple are allowed. -/
theorem actual_inclusion_finite_image {V M : ZFCModel.{0}} {n X Y a : V.obj} {g : M.obj}
    (e : Inclusion V M) (nw : V.mem n V.omega) (am : V.Map a n X)
    (bounded : ∀ t, M.mem t g → ∃ x y, t = M.ordered x y ∧ M.mem y (e.j Y))
    (dom : ∀ x, (∃ k, M.atPair (e.j a) k x) ↔ ∃ y, M.atPair g x y)
    (uniq : ∀ x y z, M.atPair g x y → M.atPair g x z → y = z) :
    ∃ h, e.j h = g := by
  have la := lift_map e am
  have inside {x y : M.obj} (xy : M.atPair g x y) : M.mem y (e.j Y) := by
    obtain ⟨u,v,eq,vy⟩ := bounded _ xy
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact vy
  obtain ⟨s,sr⟩ := M.relate (e.j n) (e.j Y) (push (e.j a) (M.env g))
    (fun q => ∃ x, M.atPair (q 2) (q 0) x ∧ M.atPair (q 3) x (q 1)) (by sets16410)
  change M.Rel (e.j n) (e.j Y) s
    (fun k y => ∃ x, M.atPair (e.j a) k x ∧ M.atPair g x y) at sr
  obtain ⟨sm,read⟩ := sr.map (by
    intro k kn
    have kx := (la.2 _ kn).2
    obtain ⟨y,gy⟩ := (dom _).mp ⟨k,kx⟩
    refine ⟨y,inside gy,⟨_,kx,gy⟩,?_⟩
    rintro z _ ⟨x,ax,xz⟩
    rw [← map_at la ax] at xz
    exact uniq _ _ _ xz gy)
  obtain ⟨b,bm,rfl⟩ := actual_inclusion_tuple e nw sm
  have eval k (kn : V.mem k n) : M.atPair g (e.j (V.app a k)) (e.j (V.app b k)) := by
    obtain ⟨x,ax,xy⟩ := read _ ((e.mem _ _).mpr kn)
    rw [← map_at la ax,lift_app e am kn,lift_app e bm kn] at xy
    exact xy
  obtain ⟨h,hr⟩ := V.relate X Y (push a (V.env b))
    (fun q => ∃ k, V.atPair (q 2) k (q 0) ∧ V.atPair (q 3) k (q 1)) (by sets16410)
  change V.Rel X Y h (fun x y => ∃ k, V.atPair a k x ∧ V.atPair b k y) at hr
  refine ⟨h,M.laws.ext _ _ ?_⟩
  intro t
  constructor
  · intro th
    obtain ⟨z,zh,rfl⟩ := (e.members _ _).mp th
    obtain ⟨x,y,xx,yy,rfl⟩ := hr.1 _ zh
    obtain ⟨k,ax,by'⟩ := (hr.2 _ _ xx yy).mp zh
    rw [e.ordered,← map_at am ax,← map_at bm by']
    exact eval _ (pair_domain am ax).1
  · intro tg
    obtain ⟨x,y,rfl,_⟩ := bounded _ tg
    obtain ⟨k,kx⟩ := (dom _).mpr ⟨y,tg⟩
    obtain ⟨i,ii,rfl⟩ := (e.members _ _).mp (pair_domain la kx).1
    have hx := (lift_app e am ii).symm.trans (map_at la kx)
    have gy := eval _ ii
    rw [hx] at gy
    have hy := uniq _ _ _ gy tg
    rw [← hx,← hy,← e.ordered]
    exact (e.mem _ _).mpr ((hr.2 _ _ (am.2 _ ii).1 (bm.2 _ ii).1).mpr
      ⟨i,(am.2 _ ii).2,(bm.2 _ ii).2⟩)

end IU13B2.Dyadic.InternalTree.Loom
