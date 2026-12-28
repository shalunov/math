import FiniteFormInternal1636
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
namespace FiniteForm
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}

def Axis (V : ZFCModel.{0}) (U X M i : V.obj) :=
  V.sub (V.ev X i) U ∧ ∃ H : GroupCode V,
    V.ev X i = H.carrier ∧ V.ev M i = H.mul ∧ Abelian H

theorem nilWord (V : ZFCModel.{0}) (U X : V.obj) : Word V U X V.empty V.empty :=
  ⟨⟨fun _ h => (V.laws.empty_spec _ h).elim,fun _ h => (V.laws.empty_spec _ h).elim⟩,
    fun _ h => (V.laws.empty_spec _ h).elim⟩

theorem code (G : GroupCode V) (U X n : V.obj) {φ : V.obj → Point G}
    (d : InternalFn V (fun x => (φ x).v)) :
    ∃ f, ∀ x, Word V U X n x → val G f x = φ x := by
  obtain ⟨W,b⟩ := words U X n
  obtain ⟨f,_,e⟩ := V.func W G.carrier _ (d (DF.input V)) (fun _ _ => Point.mem _)
  exact ⟨f,fun x h => by rw [val,e _ ((b _).mpr h),Point.read_v]⟩

theorem unary (T : Closure.Self V) (C : Cube T.H V.omega)
    (z : Axis V U X M (0 : V.N).val) : Universal C T.t U X M 0 := by
  obtain ⟨h,H,a,b,_⟩ := z
  intro f t
  obtain ⟨D⟩ := Rational.dual H T.comm
  obtain ⟨φ,_,_,r⟩ := curry D (n:=0) h a b
    (fun x => (DG.read ((DF.const _ f).ev x)).val) t
  let p := Residue.right D.eval (φ V.empty)
  obtain ⟨k,j,e⟩ := input p
  rw [←a,←b] at j
  have l := pooled h j.1
  have m := nilWord V (Pool V U T.H.carrier) X
  refine ⟨plug V (0 : V.N).val V.empty k,plug_map m.1 l,
    extend_input (n:=0) (fun _ s => (V.laws.empty_spec _ s).elim) j m.1 l,?_⟩
  intro x u
  obtain ⟨y,w,v,i,s,rfl⟩ := drop u
  have q : y = V.empty := V.map_ext v.1 (nilWord V U X).1 (fun _ d => (V.laws.empty_spec _ d).elim)
  subst y
  let g : Point H := ⟨w,by rwa [←a]⟩
  rw [start,read_feed,last (n:=0) m.1 l,last (n:=0) v.1 s]
  change Point.read _ (V.ev k g.v) = _
  rw [e,Point.read_v]
  exact r _ (nilWord V U X) g

end FiniteForm
end Interval
end IU1636.Relative
