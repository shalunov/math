import IU13BMountComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}

def Following (M : ZFCModel.{0}) (X i j : M.obj) :=
  ∀ z, M.mem z X → (M.mem z j ↔ M.mem z i ∨ z = i)

theorem following_iff (tx : M.isTrans X) (ix : M.mem i X) (jx : M.mem j X) :
    Following M X i j ↔ j = M.succ i := by
  constructor
  · intro r
    apply M.laws.ext
    intro z
    rw [M.mem_succ]
    exact ⟨fun a => (r _ (tx _ jx _ a)).mp a,
      fun a => (r _ (a.elim (tx _ ix _) (fun e => e.symm ▸ ix))).mpr a⟩
  rintro rfl
  exact fun z _ => M.mem_succ _ _

def AllRows (M : ZFCModel.{0}) (X n D A : M.obj) :=
  ∀ t, M.mem t X → (M.mem t A ↔ MapInRank M X n D t)

theorem rows_iff (h : FiniteCore M X) (nw : M.mem n M.omega) (dx : M.mem D X)
    (ax : M.mem A X) : AllRows M X n D A ↔ codes M n D A := by
  have nx := h.trans _ h.nat _ nw
  constructor
  · intro a t
    exact ⟨fun v => by
        have tx := h.trans _ ax _ v
        exact (mapInRank_iff h.trans nx dx tx).mp ((a _ tx).mp v),
      fun m => by
        have tx := h.words (h.trans _ dx) nw m
        exact (a _ tx).mpr ((mapInRank_iff h.trans nx dx tx).mpr m)⟩
  exact fun a t tx => (a t).trans (mapInRank_iff h.trans nx dx tx).symm

def ColumnRows (M : ZFCModel.{0}) (X D i j n S A : M.obj) :=
  ∀ t, M.mem t X → (M.mem t A ↔ MapInRank M X n D t ∧
    ∃ x, M.mem x X ∧ ∃ y, M.mem y X ∧ graphIn M X t j x ∧ graphIn M X t i y ∧ graphIn M X S x y)

theorem columnRows_iff {S : M.obj} (h : FiniteCore M X) (iw : M.mem i M.omega)
    (dx : M.mem D X) (sx : M.mem S X) (ax : M.mem A X) :
    ColumnRows M X D i (M.succ i) (M.succ (M.succ i)) S A ↔ LastTwo M D i S A := by
  have sw := M.laws.infinity.1.2 _ iw
  have nw := M.laws.infinity.1.2 _ sw
  have ix := h.trans _ h.nat _ iw
  have jx := h.trans _ h.nat _ sw
  have nx := h.trans _ h.nat _ nw
  have row (t) (tx : M.mem t X) : (MapInRank M X (M.succ (M.succ i)) D t ∧
      ∃ x, M.mem x X ∧ ∃ y, M.mem y X ∧ graphIn M X t (M.succ i) x ∧ graphIn M X t i y ∧ graphIn M X S x y) ↔
      M.Map t (M.succ (M.succ i)) D ∧ ∃ x y, M.atPair t (M.succ i) x ∧ M.atPair t i y ∧ M.atPair S x y := by
    rw [mapInRank_iff h.trans nx dx tx]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨x,b,y,c,z,u,r⟩
      exact ⟨x,y,(graphIn_iff h.trans tx jx b).mp z,(graphIn_iff h.trans tx ix c).mp u,
        (graphIn_iff h.trans sx b c).mp r⟩
    rintro ⟨x,y,z,u,r⟩
    have b := edge_mem h.trans tx z
    have c := edge_mem h.trans tx u
    exact ⟨x,b,y,c,(graphIn_iff h.trans tx jx b).mpr z,(graphIn_iff h.trans tx ix c).mpr u,
      (graphIn_iff h.trans sx b c).mpr r⟩
  constructor
  · intro a t
    exact ⟨fun v => ((a _ (h.trans _ ax _ v)).trans (row _ (h.trans _ ax _ v))).mp v,
      fun m => by
        have tx := h.words (h.trans _ dx) nw m.1
        exact ((a _ tx).trans (row _ tx)).mpr m⟩
  exact fun a t tx => (a t).trans (row _ tx).symm
end IU13B1.Neeman
