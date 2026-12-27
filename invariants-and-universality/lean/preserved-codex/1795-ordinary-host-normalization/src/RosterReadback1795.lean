import RosterRectangles1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Normalize
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Rl J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
variable {h a b i j r s t v w U P Q : S.{u}} {d : Row.{u}} {H : Hosts V}

namespace Row.Laws
variable (g : d.Laws V K)
include g

theorem factors (p : d.times a b r) : a ∈ d.X ∧ b ∈ d.X ∧ r ∈ d.X := by
  obtain ⟨_,_,sq,fn⟩ := g.binary
  obtain ⟨u,z⟩ := typed fn p
  obtain ⟨x,y⟩ := (prodPair sq).mp u
  exact ⟨x,y,z⟩

theorem total (x : a ∈ d.X) (y : b ∈ d.X) : ∃ z ∈ d.X, d.times a b z := by
  obtain ⟨_,_,sq,fn⟩ := g.binary
  exact (fn.2 _ ((prodPair sq).mpr ⟨x,y⟩)).1

theorem det (p : d.times a b r) (q : d.times a b s) : r.Equiv s := by
  obtain ⟨_,_,_,fn⟩ := g.binary
  exact unique fn p q

theorem inOpen (e : pairSet i U ∈ d.base) : d.atIndex i a ↔ a ∈ U := by
  constructor
  · rintro ⟨_,_,f,u⟩
    exact (PSet.Mem.congr_right (unique g.indexed f e)).mp u
  exact fun u => ⟨_,(typed g.indexed e).2,e,u⟩

theorem basicPoint (u : d.atIndex i a) : i ∈ K ∧ a ∈ d.X := by
  obtain ⟨_,o,e,w⟩ := u
  exact ⟨g.bounded _ (typed g.indexed e).1,g.subsets _ o _ w⟩

end Row.Laws

structure Reads (H : Hosts V) (h : S.{u}) (d : Row.{u}) : Prop where
  pool : sub d.X H.pool
  pt : ∀ x, H.pt h x ↔ x ∈ d.X
  one : ∀ x, H.one h x ↔ x.Equiv d.e
  mul : ∀ x y z, H.mul h x y z ↔ d.times x y z
  basic : ∀ i x, H.basic h i x ↔ d.atIndex i x

theorem readback (c : Frame V m) (l : Listed V K J L W Y) (Dg : ExactDiagram J K L Y H)
    (p : Entry V K L Y h d) : Reads H h d := by
  obtain ⟨row,mu,op⟩ := decode c l p
  have one := (projections c l p).2.1
  have hh := (typed l.fn p.edge).1
  have g := p.laws
  refine ⟨fun x hx => (Dg.pool x).mpr ⟨p.bounded _ hx,h,hh,(row x).mpr hx⟩,
    fun x => ?_,fun x => ?_,fun x y z => ?_,fun i x => ?_⟩
  · rw [Dg.rows,row]
    exact ⟨fun t => t.2.2,fun t => ⟨hh,p.bounded _ t,t⟩⟩
  · rw [Dg.units,one]
    exact ⟨fun t => t.2.2.symm,fun t =>
      ⟨hh,(PSet.Mem.congr_left t).mpr (p.bounded _ g.unit),t.symm⟩⟩
  · rw [Dg.products,mu]
    refine ⟨fun t => t.2.2.2.2,fun t => ?_⟩
    obtain ⟨a,b,u⟩ := g.factors t
    exact ⟨hh,p.bounded _ a,p.bounded _ b,p.bounded _ u,t⟩
  rw [Dg.basis,op]
  exact ⟨fun t => t.2.2.2,fun t =>
    ⟨hh,(g.basicPoint t).1,p.bounded _ (g.basicPoint t).2,t⟩⟩

namespace Reads
variable (p : Reads H h d)
include p

theorem near (g : d.Laws V K) : H.near h i a b ↔ ∃ z, d.atIndex i z ∧ d.times a z b := by
  constructor
  · rintro ⟨z,_,_,u,m⟩
    exact ⟨z,(p.basic _ _).mp u,(p.mul _ _ _).mp m⟩
  rintro ⟨z,u,m⟩
  have hz := (g.basicPoint u).2
  exact ⟨z,p.pool _ hz,(p.pt _).mpr hz,(p.basic _ _).mpr u,(p.mul _ _ _).mpr m⟩

theorem operations (g : d.Laws V K) : H.Operations h d.e := by
  refine ⟨fun _ _ u => (p.one _).mp u,?_,?_⟩
  · intro x _ px y _ py
    obtain ⟨z,hz,m⟩ := g.total ((p.pt _).mp px) ((p.pt _).mp py)
    exact ⟨_,p.pool _ hz,(p.pt _).mpr hz,(p.mul _ _ _).mpr m⟩
  intro x _ _ y _ _ z _ m
  exact (p.pt _).mpr (g.factors ((p.mul _ _ _).mp m)).2.2

end Reads

end IU1795.Ordinary.Normalize
end
