import HeisenbergTests1636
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
namespace Heisenberg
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
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {A' : Twist b'} {K' : Point G → Prop} {c' : Character K' D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}



theorem subchart (l : Law P₁) (a : BorelSet P₁ K') (r : Restriction K' H) :
    ∃ Q : Presentation V H.carrier, Law Q := by
  have b : acceptable P₁ H.carrier := by
    refine ⟨r.sub,?_⟩
    intro Z A α t u
    refine (a t (Law.read u)).congr ?_
    intro z i
    let x : Point G := ⟨_,u.2.1 z i⟩
    change K' (Point.read G x.v) ↔ V.mem x.v H.carrier
    rw [Point.read_v,r.image]
  let Q := Charts.restrict P₁ b H.unit_mem
  have e {Z A} {u : V.obj → Point H} :
      Sample Q Z A u ↔ Sample P₁ Z A (fun t => r.val (u t)) := by
    simp only [Sample,Presentation.Plot,r.inc]
    constructor
    · exact fun h => ⟨h.1,fun _ _ => r.sub _ (Point.mem _),h.2.2⟩
    exact fun h => ⟨h.1,fun _ _ => Point.mem _,h.2.2⟩
  refine ⟨Q,⟨?_,?_⟩⟩
  · intro Z A u v t i j
    apply e.mpr
    simp only [r.times]
    exact l.mul t (e.mp i) (e.mp j)
  intro Z A u t i
  apply e.mpr
  simp only [r.toArrow.inverse]
  exact l.inv t (e.mp i)

theorem into_sub (r : Restriction K' H) (q : Arrow T' G) (i : Function.Injective q.val)
    (a : ∀ x, K' (q.val x)) : ∃ p : Arrow T' H, Function.Injective p.val := by
  let v (x) := Point.read H (q.val x).v
  have h (x) : r.val (v x) = q.val x := r.back (a x)
  refine ⟨⟨v,fun d => DG.read (q.df d).val,?_⟩,?_⟩
  · intro x y
    apply r.inj
    rw [r.times,h,h,h,q.times]
  intro x y e
  exact i ((h x).symm.trans ((congrArg r.val e).trans (h y)))

theorem sub_two (r : Restriction K' H) (a : Two G) : Two H := by
  intro x y z
  apply r.inj
  have e (x y) : r.val ⁅x,y⁆ = ⁅r.val x,r.val y⁆ := by
    simp only [commutatorElement_def,r.times,r.toArrow.inverse]
  rw [e,e,a,r.toArrow.one]

theorem sub_derived (r : Restriction K' H) (a : ∀ x, K' x → ∀ y : Point G, power ⁅x,y⁆ n' = 1) :
    Derived H n' := by
  intro x y
  apply r.inj
  rw [r.toArrow.pow,r.toArrow.one]
  simp only [commutatorElement_def,r.times,r.toArrow.inverse]
  exact a _ (r.mem x) _

end Heisenberg
end Interval
end IU1636.Relative
