import SparseAtom1636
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
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Sparse
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}
open Exponents
variable {G H D' : GroupCode V} {C' : Cube G I}
variable {x' y' : Point G} {Q' : Presentation V I}
variable {u' v' : V.obj → Point G}
variable {P'' : Presentation V G.carrier}

theorem Layout.insertion (B' : Sum G I) {R' : Presentation V B'.H.carrier}
    (l : Layout Q' P'' G.id R') (a : Family V Z A)
    (u : Q'.Plot Z A α) (v : Sample P'' Z A u') :
    Sample R' Z A (fun t => B'.atom (α t) (u' t)) := by
  let c : Cover Q' Z A :=
    ⟨V.omega,V.refl_bound _,fun _ => α,fun _ t => u.1 t,fun _ => u⟩
  have d : InternalFn V (fun t => (B'.atom (α t) (u' t)).v) := fun t => (B'.atomD (u.1 t) (v.dg t)).val
  refine l.from_cover a d (fun _ _ => Point.mem _) c ?_ ?_
  · intro t _ i b n
    rw [B'.atom_val _ _ b] at n
    have e : i = α t := Classical.byContradiction fun w => n (ite_eq_right w)
    exact ⟨_,bit_zero V,e.symm⟩
  intro β h
  have f : InternalFn V (fun t => if β t = α t then (u' t).v else G.id) :=
    fun t => branch (DP.eq (h.1 t.up) (u.1 t.up)) (v.1 t) (DF.const _ _)
  have p := choose_plot (α:=fun t => (u' t).v) (β:=fun _ => G.id) P'' a
    (Q'.equal_plot a h u) f v (P''.const a G.unit_mem)
  exact plot_congr _ p (fun t => (d t).ev (h.1 t)) fun _ b => (B'.atom_val _ _ (h.2.1 _ b)).symm

theorem standard_sum (Q' : Presentation V I) (a : Abelian G) (l : Law P'') :
    ∃ (B' : Sum G I) (R' : Presentation V B'.H.carrier) (r : Realization R'),
      Layout Q' P'' G.id R' ∧ Law R' ∧
      Discrete.StandardAbelian V.toSets r.R r.M (R'.put B'.H.id) r.J R'.K ∧
      ∀ {Z A} {α : V.obj → V.obj} {u : V.obj → Point G}, Family V Z A →
        Q'.Plot Z A α → Sample P'' Z A u → Sample R' Z A (fun t => B'.atom (α t) (u t)) := by
  obtain ⟨B⟩ := direct_sum a I
  obtain ⟨R,h⟩ := layout Q' P'' G.unit_mem B.carrier
  have k := h.law B l
  obtain ⟨r⟩ := realize k
  exact ⟨B,R,r,h,k,r.abelian B.abelian,fun a u v => h.insertion B a u v⟩
end Sparse
end Interval
end IU1636.Relative
