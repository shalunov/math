import ExponentsExtension1636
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
variable {U W F L M H I J E u w z n m d e : V.obj}
namespace Exponents
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' : Point G} {i' j' k' l' : V.N}
variable {R' S' : Point G → Point H → Prop} {u' v' z' : Point H}
variable {base valid clean : Point G → Point H → Prop}

open IU16410.Construct (sep sep_df sep_iff)
open IU16410 (FiniteSet)
def cut (V : ZFCModel.{0}) (x : V.obj) (n : V.N) := sep V n.val (fun t => V.mem t x)

theorem cut_iff (x : V.obj) (n : V.N) (t) :
    V.mem t (cut V x n) ↔ V.mem t n.val ∧ V.mem t x :=
  sep_iff (by cells1634) _

theorem cutD {α : 𝒳 → V.obj} {β : 𝒳 → V.N} (a : DF 𝒞 α) (b : DN 𝒞 β) :
    DF 𝒞 (fun t => cut V (α t) (β t)) :=
  sep_df b (fun t y => V.mem y (α t)) (DP.mem (DF.here _) a.up) (fun _ => by cells1634)

structure Tree (V : ZFCModel.{0}) where
  F : V.obj
  low : V.AtMost F V.omega
  iff : ∀ x, V.mem x F ↔ V.sub x V.omega ∧ FiniteSet V x

theorem tree (V : ZFCModel.{0}) : Nonempty (Tree V) := by
  obtain ⟨F,m,v⟩ := finite_subsets (omegaInf V) (V.refl_bound _)
  exact ⟨F,m,v⟩

namespace Tree
variable (D : Tree V)
abbrev nodes := cross V V.omega D.F

theorem small : V.AtMost D.nodes V.omega :=
  product_low (cross_spec V _ _) (omegaInf V) (V.refl_bound _) D.low

theorem has (x : V.obj) (n : V.N) : V.mem (V.ordered n.val (cut V x n)) D.nodes := by
  have a : V.sub (cut V x n) n.val := fun _ h => ((cut_iff x n _).mp h).1
  exact pair_mem n.nat ((D.iff _).mpr ⟨fun _ h => V.omega_ord.1 _ n.nat _ (a _ h),
    finite_of_le (sub_bound a) n.nat⟩)
end Tree

structure Paths (G : GroupCode V) where
  f : V.obj
  labels : V.Map f G.carrier (V.power V.omega)
  inj : V.InjOn f G.carrier

namespace Paths
variable (L : Paths G)

def path (x : Point G) (n : V.N) := V.ordered n.val (cut V (V.ev L.f x.v) n)

theorem df {u : 𝒳 → Point G} {v : 𝒳 → V.N} (a : DG 𝒞 u) (b : DN 𝒞 v) :
    DF 𝒞 (fun z => L.path (u z) (v z)) :=
  DF.ordered b (cutD ((DF.const _ L.f).ev a.val) b)

theorem depth (x : Point G) (n : V.N) : topN V (L.path x n) = n := by
  simp only [path,topN,π₀_pair,N.read_val]

theorem apart (h : x' ≠ y') :
    ∃ k : V.N, ∀ n : V.N, k ≤ n → L.path x' n ≠ L.path y' n := by
  have d : ∃ t, ¬(V.mem t (V.ev L.f x'.v) ↔ V.mem t (V.ev L.f y'.v)) := by
    by_contra! e
    exact h (Point.ext (ev_inj L.labels L.inj x'.mem y'.mem (V.laws.ext _ _ e)))
  obtain ⟨t,w⟩ := d
  have f : V.mem t V.omega := by
    by_contra a
    exact w ⟨fun u => (a ((V.laws.power_spec _ _).mp (ev_mem L.labels x'.mem) _ u)).elim,
      fun u => (a ((V.laws.power_spec _ _).mp (ev_mem L.labels y'.mem) _ u)).elim⟩
  refine ⟨(N.mk t f).next,fun n l e => ?_⟩
  have u : V.mem t n.val := N.next_le_iff.mp l
  apply w
  have j := (ordered_inj (M:=V) e).2
  exact ((and_iff_right u).symm.trans (cut_iff _ _ _).symm).trans
    ((iff_of_eq (congrArg (V.mem t) j)).trans ((cut_iff _ _ _).trans (and_iff_right u)))
end Paths

end Exponents
end Interval
end IU1636.Relative
