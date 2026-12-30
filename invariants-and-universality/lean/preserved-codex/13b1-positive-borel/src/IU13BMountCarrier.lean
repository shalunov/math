import IU13BMountNormal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}

structure Stocked (M : ZFCModel.{0}) (X : M.obj) : Prop extends Stage M X where
  bounds : Bounds M X
  lists : HasLists M X X

theorem initial_stock (cf : M.Cofinality κ κ) (w : M.mem M.omega κ) (p : levels M κ H) :
    Stocked M (M.app H κ) :=
  ⟨initial cf w p,rank_bounds cf.1.1 (regular_limit cf w) p,regular_lists cf w p⟩

theorem Next.stocked {φ e : M.obj} (n : Next M P B φ F H X j A s e D ρ σ) :
    Stocked M X := ⟨n.stock,n.bounds,n.lists⟩

/-- All table laws here refer to the unshifted stocks in the issuer. -/
structure SourceTables (M : ZFCModel.{0}) (Y κ ρ E F H K l r : M.obj) : Prop where
  crit : M.mem κ Y
  supp : M.mem ρ Y
  unary : M.mem E Y
  binary : M.mem F Y
  ternary : M.mem H Y
  book : M.mem K Y
  domains : Issued M Y κ ρ E F
  coordinates : Decoder M Y κ ρ E F l r
  boolean : Cube M κ ρ E F H
  normal : OrderProjection M κ ρ F H
  cylinders : Cylinders M κ ρ F K
  complete : StageComplete M Y κ ρ K

structure Lifted (M : ZFCModel.{0}) (Q σ κ ρ E F H l r T R P G : M.obj) : Prop extends
    Shifted M Q σ κ ρ E F T R P G where
  rect : Rectangles M Q (M.app σ κ) (M.app σ E) (M.app σ F)
  domain : TestDomain M Q (M.app σ κ) (M.app σ F)
  codes : Decoder M Q (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app σ F) (M.app σ l) (M.app σ r)
  boolean : Cube M (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app σ F) (M.app σ H)
  normal : OrderProjection M (M.app σ κ) (M.app σ ρ) (M.app σ F) (M.app σ H)

theorem SourceTables.lift (t : SourceTables M Y κ ρ E F H K l r)
    (q : Stocked M Q) (x : Stocked M X) (ty : M.isTrans Y)
    (e : Elementary M Y X σ) (nr : M.mem M.omega ρ)
    (kq : M.mem (M.app σ κ) Q) (z : AgreeOn M X Q (M.app σ κ) L) (kl : M.sub (M.app σ κ) L) :
    ∃ T R P G, Lifted M Q σ κ ρ E F H l r T R P G := by
  have y := x.toLocal.down e ty (ty _ t.supp _ nr)
  have u := y.toFiniteCore
  have f := lists_fiber x.toFiniteCore x.bounds x.lists (e.1.2 _ t.supp).1 (e.1.2 _ t.book).1
    (t.cylinders.image u e x.trans t.crit t.supp t.binary t.book)
    (t.complete.image u e x.trans t.crit t.supp t.book)
  have c := t.boolean.image u e x.trans t.crit t.supp t.unary t.binary t.ternary
  have d := t.coordinates.image t.domains.stocks e ty x.trans t.crit t.supp t.unary t.binary nr z kl
  have b := (t.domains.image y e x.trans t.crit t.supp t.unary t.binary).stocks
  have a := b.rectangles q.toLocal kq x.toLocal (e.1.2 _ t.crit).1 z kl c
  have g := b.domain q.toLocal kq z kl
  obtain ⟨_,_,_,_,_,T,R,P,G,v⟩ := actual_shifted_carrier e t.crit t.supp t.unary t.binary t.ternary
    c a g d q.toLocal q.bounds kq f
  exact ⟨T,R,P,G,v,a,g,d,c,t.normal.image u e x.trans t.crit t.supp t.binary t.ternary⟩
end IU13B1.Neeman
