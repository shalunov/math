import LabelledPlacement1636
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
namespace Labelled
open Quadratic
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
variable {C' : Layout P X Y}
variable {R' : Free P}
variable {lie : Bool} {G': Space s}
variable {D' : Layout Q (Tags V) V.omegaTwo}

structure Reading (D' : Layout Q (Tags V) V.omegaTwo) (G' : Space s)
    (J f l k r t p : V.obj) (γ δ : V.obj → V.obj → V.obj) : Prop
    extends Matched D' G' J f l k r t where
  terminal : ∀ ⦃x y⦄, V.mem x G'.X → V.mem y G'.X → V.ev p (V.ev r (γ x y)) = Q.O
  decoded : ∀ ⦃i j⦄, V.mem i J → V.mem j J →
    δ (V.ev l i) (V.ev l j) = V.ev r (γ (V.ev f i) (V.ev f j))

theorem reading (h : V.Next V.omegaTwo T) (d : Decoder V Q.X δ) (q : Retraction D' p)
    (g : TripleFree G' γ) (a : Aligned G' T J f C)
    (m : ∀ ⦃x y⦄, V.mem x G'.X → V.mem y G'.X → V.mem (γ x y) C) :
    ∃ l k r t, Reading D' G' J f l k r t p γ δ := by
  obtain ⟨k,n,s⟩ := a.low
  obtain ⟨R,_,v,w⟩ := a.toBasis.prescribe (Q:=Q) (α:=fun i => D'.val (V.ev k i))
    (fun x => D'.valDF ((DF.const _ _).ev x)) (fun _ x => D'.val_mem (ev_mem n x))
  let M := fun i j => V.ev R (γ (V.ev f i) (V.ev f j))
  have b : Binary V M := fun x y => v.df (g.df ((DF.const _ _).ev x) ((DF.const _ _).ev y))
  obtain ⟨l,c,i,e⟩ := d.read J a.low M b (fun _ _ x y =>
    v.into ((g.right (a.mem x)).into (a.mem y)))
  obtain ⟨r,t,u⟩ := matched D' a.toBasis c i n s
  refine ⟨l,k,r,t,u,?_,?_⟩
  · intro x y hx hy
    apply a.initial h (q.lin.compose u.go) _ (m hx hy)
    intro j j' z
    rw [u.early j' z,q.val (ev_mem n j')]
  intro j j' x y
  refine (e _ _ x y).trans (a.agree h v u.go ?_ ((g.right (a.mem x)).into (a.mem y))
    (m (a.mem x) (a.mem y)))
  exact fun _ t z => (w _ t).trans (u.early t z).symm

theorem pair_map (v : Linear G' Q α) (a : V.sub U P.X) (k : V.mem x G'.X)
    (l : V.mem y G'.X) (h : R'.Pairs G' U x y) : R'.Pairs Q U (α x) (α y) := by
  intro z u i j b c
  have t := typed R'.D.basis (R'.slot_mem b c) (a _ u)
  have r := typed R'.D.basis (R'.slot_mem c b) (a _ u)
  rw [Free.wt,Free.wt,←v.smul t k,←v.smul r l,←v.add (G'.smul t k) (G'.smul r l)]
  exact (congrArg α (h z u i j b c)).trans v.zero

theorem diag_map (v : Linear G' Q α) (a : V.sub U P.X) (k : V.mem x G'.X)
    (h : R'.Diagonal G' U x) : R'.Diagonal Q U (α x) := by
  intro z u i b
  have t := typed R'.D.basis (R'.slot_mem b b) (a _ u)
  rw [Free.wt,←v.smul t k]
  exact (congrArg α (h z u i b)).trans v.zero

end Labelled
end Interval
end IU1636.Relative
