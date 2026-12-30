import IU13BMountRectangles
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

variable {U : M.obj}

def PowAt (M : ZFCModel.{0}) (X A U : M.obj) :=
  ∀ y, M.mem y U ↔ M.mem y X ∧ M.sub y A

theorem Stocks.internal_power (h : Stocks M X) (ax : M.mem A X) :
    ∃ U, M.mem U X ∧ PowAt M X A U := by
  obtain ⟨U,u,r⟩ := h.powers _ ax
  exact ⟨U,u,fun y => ⟨fun a => ⟨h.trans _ u _ a,(r y (h.trans _ u _ a)).mp a⟩,
    fun a => (r y a.1).mpr a.2⟩⟩

theorem PowAt.image (p : PowAt M Y A U) (e : Elementary M Y X j)
    (ty : M.isTrans Y) (tx : M.isTrans X) (ay : M.mem A Y) (uy : M.mem U Y) :
    PowAt M X (M.app j A) (M.app j U) := by
  have q := e.transfer3 (((member M 2 1).iff
    (((member M 3 2).imp (member M 3 0)).all 3)).all 2) ay uy ay
  have l : ∀ y, M.mem y X → (M.mem y (M.app j U) ↔
      ∀ i, M.mem i X → M.mem i y → M.mem i (M.app j A)) :=
    q.mp (fun y hy => ⟨fun m i _ => ((p _).mp m).2 i,
      fun a => (p _).mpr ⟨hy,fun i iy => a i (ty _ hy _ iy) iy⟩⟩)
  intro y
  exact ⟨fun m => by
    have yx := tx _ (e.1.2 _ uy).1 _ m
    exact ⟨yx,fun i h => (l _ yx).mp m i (tx _ yx _ h) h⟩,
    fun ⟨yx,s⟩ => (l _ yx).mpr (fun i _ => s i)⟩

theorem square_image (p : M.Product A A I) (e : Elementary M Y X j)
    (ty : M.isTrans Y) (h : FiniteCore M X) (ay : M.mem A Y) (iy : M.mem I Y) :
    M.Product (M.app j A) (M.app j A) (M.app j I) := by
  have o := ordered_test M 2 3 4 (by decide) (by decide) (by decide)
  have q := e.transfer3 (((member M 2 1).iff (((member M 3 0).and
    (((member M 4 0).and o).some 4)).some 3)).all 2) ay iy ay
  have l : ∀ z, M.mem z X → (M.mem z (M.app j I) ↔ PairedIn M X (M.app j A) z) := by
    apply q.mp
    intro z zy
    change M.mem z I ↔ PairedIn M Y A z
    rw [p]
    constructor
    · rintro ⟨x,y,a,b,rfl⟩
      have xy := ty _ ay _ a
      have yy := ty _ ay _ b
      exact ⟨_,xy,a,_,yy,b,(ordered_in_iff ty zy xy yy).mpr rfl⟩
    rintro ⟨x,xy,a,y,yy,b,k⟩
    exact ⟨x,y,a,b,(ordered_in_iff ty zy xy yy).mp k⟩
  intro z
  constructor
  · intro m
    have zx := h.trans _ (e.1.2 _ iy).1 _ m
    obtain ⟨x,xx,a,y,yx,b,k⟩ := (l _ zx).mp m
    exact ⟨x,y,a,b,(ordered_in_iff h.trans zx xx yx).mp k⟩
  rintro ⟨x,y,a,b,rfl⟩
  have xx := h.trans _ (e.1.2 _ ay).1 _ a
  have yx := h.trans _ (e.1.2 _ ay).1 _ b
  have zx := h.ordered xx yx
  exact (l _ zx).mpr ⟨x,xx,a,y,yx,b,(ordered_in_iff h.trans zx xx yx).mpr rfl⟩
end IU13B1.Neeman
