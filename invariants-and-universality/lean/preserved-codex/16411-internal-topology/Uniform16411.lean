import Quotient16411

/-! The quotient uniformity from a countable internal scale. The basic
opens are the interiors of the symmetric invariant entourage sections. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace IU16411.Top
open IU16410 ZFCModel
universe u
variable {M : ZFCModel.{u}} {G : GroupCode M} {s u X m e n q t i : M.obj}

def Deep (V u : M.obj) (x y : Pt G) :=
  ∃ j, M.mem j M.omega ∧ ∀ z : Pt G, Near (M.app u j) y z → Near V x z

theorem Scale.deep_in {x y : Pt G} {V} (h : Scale G s u) (d : Deep V u x y) : Near V x y := by
  obtain ⟨j,hj,f⟩ := d
  exact f y (h.refl hj y)

theorem Scale.deep_nhds {x y : Pt G} {V} (h : Scale G s u) (d : Deep V u x y) :
    ∃ j, M.mem j M.omega ∧ ∀ z : Pt G, Near (M.app u j) y z → Deep V u x z := by
  obtain ⟨j,hj,f⟩ := d
  exact ⟨_,nextN hj,fun _ a => ⟨_,nextN hj,fun _ b => f _ (h.tri hj a b)⟩⟩

theorem Scale.deep_same {x y z : Pt G} {V} (h : Scale G s u) (d : Deep V u x y)
    (k : Same u y z) : Deep V u x z := by
  obtain ⟨j,hj,f⟩ := h.deep_nhds d
  exact f z (k j hj)

def BallP (M : ZFCModel.{u}) (A m n u q x V p : M.obj) :=
  ∃ y, M.atPair q y p ∧ ∃ j W, M.atPair u j W ∧
    ∀ z, M.mem z A → Close M m n W y z → Close M m n V x z

def Window (M : ZFCModel.{u}) (A m n u q x V D : M.obj) :=
  ∀ p, M.mem p D ↔ BallP M A m n u q x V p

theorem Raw.ball (r : Raw G u X m e n q) (h : Scale G s u) {x y : Pt G} {V} :
    BallP M G.carrier G.mul G.inv u q x.val V (valQ q y) ↔ Deep V u x y := by
  constructor
  · rintro ⟨w,p,j,W,f,b⟩
    let a : Pt G := ⟨w,(pair_domain r.graph p).1⟩
    apply h.deep_same (y := a) _ ((r.ker a y).mp (map_at r.graph p))
    rw [← map_at h.graph f] at b
    exact ⟨j,(pair_domain h.graph f).1,fun z k =>
      (close_iff _ x z).mp (b z.val z.property ((close_iff _ a z).mpr k))⟩
  · rintro ⟨j,hj,k⟩
    exact ⟨_,(r.graph.2 _ y.property).2,j,_,(h.graph.2 _ hj).2,fun z hz p =>
      (close_iff _ x ⟨z,hz⟩).mpr (k ⟨z,hz⟩ ((close_iff _ y ⟨z,hz⟩).mp p))⟩

theorem Raw.window (r : Raw G u X m e n q) (x : Pt G) (V : M.obj) :
    ∃ D, Window M G.carrier G.mul G.inv u q x.val V D := by
  obtain ⟨D,d⟩ := M.cut X (push G.carrier (push G.mul (push G.inv
    (push u (push q (push x.val (M.env V)))))))
    (fun a => BallP M (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 0))
    (by unfold BallP Close Half Mult; sets16410)
  refine ⟨D,fun p => (d p).trans ?_⟩
  exact ⟨And.right,fun h => ⟨by obtain ⟨_,k,_⟩ := h; exact (pair_domain r.graph k).2,h⟩⟩

theorem window_sub (r : Raw G u X m e n q) {x V D}
    (w : Window M G.carrier G.mul G.inv u q x V D) : M.sub D X := by
  intro p hp
  obtain ⟨_,k,_⟩ := (w _).mp hp
  exact (pair_domain r.graph k).2

def Local (u q U : M.obj) (x : Pt G) :=
  ∃ i, M.mem i M.omega ∧ ∀ y : Pt G, Near (M.app u i) x y → M.mem (valQ q y) U

def OpenAt (M : ZFCModel.{u}) (A m n u q U : M.obj) :=
  ∀ x, M.mem x A → Visits M q x U →
    ∃ i V, M.atPair u i V ∧ ∀ y, M.mem y A → Close M m n V x y → Visits M q y U

structure Uniform (G : GroupCode M) (s u X m e n q t : M.obj) : Prop where
  scale : Scale G s u
  raw : Raw G u X m e n q
  opens : ∀ U, M.mem U t ↔ M.sub U X ∧ ∀ x : Pt G, M.mem (valQ q x) U → Local u q U x

theorem uniform (r : Raw G u X m e n q) (h : Scale G s u) :
    ∃ t, Uniform G s u X m e n q t := by
  obtain ⟨t,f⟩ := M.cut (M.power X) (push G.carrier (push G.mul (push G.inv (push u (M.env q)))))
    (fun z => OpenAt M (z 1) (z 2) (z 3) (z 4) (z 5) (z 0))
    (by unfold OpenAt Close Half Mult Visits; sets16410)
  refine ⟨t,h,r,fun U => (f U).trans (and_congr (M.laws.power_spec _ _) ?_)⟩
  change OpenAt M G.carrier G.mul G.inv u q U ↔ _
  constructor
  · intro a x hx
    obtain ⟨j,V,p,b⟩ := a _ x.property ((visits r.graph x.property).mpr hx)
    rw [← map_at h.graph p] at b
    exact ⟨_,(pair_domain h.graph p).1,fun y hy => (visits r.graph y.property).mp
      (b _ y.property ((close_iff _ x y).mpr hy))⟩
  · intro a x hx b
    obtain ⟨i,hi,k⟩ := a ⟨x,hx⟩ ((visits r.graph hx).mp b)
    exact ⟨_,_,(h.graph.2 i hi).2,fun y hy d => (visits r.graph hy).mpr
      (k ⟨y,hy⟩ ((close_iff _ ⟨x,hx⟩ ⟨y,hy⟩).mp d))⟩

variable (a : Uniform G s u X m e n q t)

theorem Uniform.win_open {V D} (x : Pt G) (w : Window M G.carrier G.mul G.inv u q x.val V D)
    (a : Uniform G s u X m e n q t) : M.mem D t := by
  refine (a.opens D).mpr ⟨window_sub a.raw w,?_⟩
  intro y hy
  obtain ⟨j,hj,f⟩ := a.scale.deep_nhds ((a.raw.ball (x := x) (y := y) a.scale).mp ((w _).mp hy))
  exact ⟨j,hj,fun z k => (w _).mpr ((a.raw.ball (x := x) (y := z) a.scale).mpr (f z k))⟩

def Center (G : GroupCode M) (u q : M.obj) (x : Pt G) (i D : M.obj) :=
  Window M G.carrier G.mul G.inv u q x.val (M.app u i) D

theorem Uniform.win {x : Pt G} (hi : M.mem i M.omega)
    (a : Uniform G s u X m e n q t) : ∃ D, Center G u q x i D ∧ M.mem D t ∧
      M.mem (valQ q x) D ∧ ∀ y : Pt G, M.mem (valQ q y) D → Near (M.app u i) x y := by
  obtain ⟨D,w⟩ := a.raw.window x (M.app u i)
  refine ⟨D,w,a.win_open x w,(w _).mpr ((a.raw.ball (x := x) (y := x) a.scale).mpr
    ⟨i,hi,fun _ h => h⟩),?_⟩
  exact fun y h => a.scale.deep_in ((a.raw.ball (x := x) (y := y) a.scale).mp ((w _).mp h))

theorem Uniform.cont (a : Uniform G s u X m e n q t) : ContinuousOn M G.carrier s t q := by
  intro U v x hx e
  obtain ⟨i,hi,k⟩ := ((a.opens U).mp v).2 ⟨x,hx⟩ e
  obtain ⟨V,hV,hxV,l⟩ := a.scale.neighborhood hi ⟨x,hx⟩
  exact ⟨V,hV,hxV,fun y hy => k ⟨y,a.scale.top.subsets _ hV _ hy⟩ (l _ hy)⟩

end IU16411.Top
