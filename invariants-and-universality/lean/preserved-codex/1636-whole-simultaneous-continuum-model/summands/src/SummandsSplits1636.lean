import SummandsValues1636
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
namespace Summands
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
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H} {A' : Alphabet V} {i' k' : V.N}

namespace Alphabet
variable (A' : Alphabet V)

theorem back (u : 0 < n') (a : power x' n' = 1) :
    ∃ q : Arrow A'.L G, ∀ y i, (A'.project n').val y = power (root A'.C n' u) i →
      q.val y = power x' i := by
  let p := A'.project n'
  let b := root A'.C n' u
  have h : Compatible b x' := by
    intro k e
    obtain ⟨s,rfl⟩ := (A'.C.exact_order _ u).mult u e
    rw [Exponents.mul,a,unit]
  obtain ⟨r,t⟩ := V.defineRel A'.L.carrier V.omega
    (fun x i => p.val (Point.read A'.L x) = power b (N.read V i))
    (IU16410.DP.eqG (p.df (DG.read DF.here1))
      (internal_power (DG.const _ _) (DN.read (DF.here _))))
  obtain ⟨f,m,d⟩ := select t (fun x _ => by
    obtain ⟨k,e⟩ := all_roots A'.C u (A'.r.mem (Point.read A'.L x) n')
    exact ⟨_,k.nat,by rw [N.read_val];exact e⟩)
  let l (y : Point A'.L) := N.read V (V.ev f y.v)
  have e (y : Point A'.L) : p.val y = power b (l y) := by
    unfold l
    rw [ev_map m y.mem]
    simpa only [Point.read_v] using d _ y.mem
  refine ⟨⟨fun y => power x' (l y),
    fun v => internal_power (DG.const _ _) (DN.read ((DF.const _ f).ev v.val)),?_⟩,
    fun y _ g => coincide h ((e y).symm.trans g)⟩
  intro y z
  rw [←Exponents.add]
  apply coincide h
  rw [←e,Exponents.add,←e,←e,p.times]

theorem split (u : 0 < n') (a : power x' n' = 1) :
    ∃ (y : Point A'.L) (q : Arrow A'.L G), Compatible x' y ∧ q.val y = x' := by
  obtain ⟨s,t⟩ := (trivial G).period x'
  have h := (t.bound u a).1
  obtain ⟨y,e,d⟩ := A'.generator h
  obtain ⟨q,l⟩ := A'.back (x':=x') h t.1
  refine ⟨y,q,?_,(l y 1 (by rw [first];exact d)).trans (first _)⟩
  intro i c
  obtain ⟨k,rfl⟩ := t.2 _ c
  rw [Exponents.mul,e,unit]
end Alphabet

end Summands
end Interval
end IU1636.Relative
