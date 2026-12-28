import QuadraticIndex1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}

structure Layout (P : Space s) (X Y : V.obj) where
  idx : Index V X Y
  f : V.obj
  basis : Axes P idx.I f

theorem layout (s : Scalars V) (d : V.AtMost s.base V.omegaTwo)
    (a : V.AtMost X V.omegaTwo) (b : V.AtMost Y V.omegaTwo) :
    ∃ P : Space s, V.AtMost P.X V.omegaTwo ∧ Nonempty (Layout P X Y) := by
  obtain ⟨t⟩ := index V X Y
  obtain ⟨P,f,w,j⟩ := axes s d (t.small a b) t.ord
  exact ⟨P,w,⟨t,f,j⟩⟩

namespace Layout
variable (D : Layout P X Y)
def gen (x : V.obj) := V.ev D.f (D.idx.lin x)
def val (y : V.obj) := V.ev D.f (D.idx.out y)
theorem genDF : InternalFn V D.gen := fun t => (DF.const _ _).ev (D.idx.linDF t)
theorem valDF : InternalFn V D.val := fun t => (DF.const _ _).ev (D.idx.outDF t)
theorem gen_mem (a : V.mem x X) : V.mem (D.gen x) P.X := D.basis.mem (D.idx.first a)
theorem val_mem (a : V.mem y Y) : V.mem (D.val y) P.X := D.basis.mem (D.idx.last a)

theorem ext (a : Linear P Q α) (b : Linear P Q β)
    (h : ∀ x, V.mem x X → α (D.gen x) = β (D.gen x))
    (k : ∀ y, V.mem y Y → α (D.val y) = β (D.val y)) :
    ∀ ⦃x⦄, V.mem x P.X → α x = β x := by
  apply D.basis.toBasis.ext a b
  intro i t
  rcases D.idx.cases t with ⟨x,m,rfl⟩|⟨y,m,rfl⟩
  · exact h _ m
  exact k _ m

def split (α β : V.obj → V.obj) (i : V.obj) :=
  if π₀ V (V.ev D.idx.dec i) = V.empty then α (π₁ V (V.ev D.idx.dec i)) else β (π₁ V (V.ev D.idx.dec i))

theorem splitDF (a : InternalFn V α) (b : InternalFn V β) : InternalFn V (D.split α β) := by
  intro _ _ f t
  have l := (DF.const _ D.idx.dec).ev t
  exact branch (DP.eq (fieldDF _ false l.up) (DF.const _ _)) (a (fieldDF _ true l)) (b (fieldDF _ true l))

theorem split_left (α β : V.obj → V.obj) (m : V.mem x X) :
    D.split α β (D.idx.lin x) = α x := by
  rw [split,D.idx.left m,π₀_pair,π₁_pair,ite_eq_left rfl]

theorem split_right (α β : V.obj → V.obj) (m : V.mem y Y) :
    D.split α β (D.idx.out y) = β y := by
  rw [split,D.idx.right m,π₀_pair,π₁_pair,ite_eq_right (Ne.symm (Equations.tags_ne V))]

theorem prescribe (a : InternalFn V α) (b : InternalFn V β)
    (h : ∀ x, V.mem x X → V.mem (α x) Q.X) (k : ∀ y, V.mem y Y → V.mem (β y) Q.X) :
    ∃ r, Linear P Q (V.ev r) ∧ (∀ x, V.mem x X → V.ev r (D.gen x) = α x) ∧
      (∀ y, V.mem y Y → V.ev r (D.val y) = β y) := by
  have c (i) (t : V.mem i D.idx.I) : V.mem (D.split α β i) Q.X := by
    rcases D.idx.cases t with ⟨x,m,rfl⟩|⟨y,m,rfl⟩
    · rw [D.split_left _ _ m]
      exact h _ m
    rw [D.split_right _ _ m]
    exact k _ m
  obtain ⟨r,_,u,e⟩ := D.basis.toBasis.prescribe (Q:=Q) (D.splitDF a b) c
  exact ⟨r,u,fun _ m => (e _ (D.idx.first m)).trans (D.split_left _ _ m),
    fun _ m => (e _ (D.idx.last m)).trans (D.split_right _ _ m)⟩
end Layout

end Quadratic
end Interval
end IU1636.Relative
