import ExpandSlice1636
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
namespace Expand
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
open FiniteForm (Triple)
open Values (Linear)
variable {D E : GroupCode V} {B : Cube D V.omega} {L : Cube H V.omega}
variable {R : Presentation V D.carrier}
variable {i j k n m r s : V.N}
variable {x y z : Point C.H}
variable {f g : V.N → Point D}
open Cyclic (Basis whole hull_le)
open Summands (Compatible)
open Signs (put read_put kept putD act actD active codes save saved recover)
variable {φ ψ τ : Point C.H → Point D}
variable {Q : Cube D C.H.carrier}

structure Rows (C : Cube G V.omega) (I : V.obj) (k : V.N) (φ : Point C.H → Point D) where
  map : Point C.H → Arrow G D
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point C.H} {u : 𝒳 → Point G},
    DG 𝒞 x → DG 𝒞 u → DG 𝒞 (fun z => (map (x z)).val (u z))
  letter : ∀ x u, part G I u → (map x).val u = φ (put C x k u)

theorem rows (b : Basis (whole G) I) (a : Abelian G) (h : Abelian D)
    (d : Internal φ) (l : Allowed C n φ) (v : k ≤ n) : Nonempty (Rows C I k φ) := by
  obtain ⟨Q⟩ := cube h C.H.carrier
  let F (u : Point G) (i) := φ (put C (Point.read C.H i) k u)
  have t (u) : InternalFn V (fun i => (F u i).v) :=
    fun i => (d (putD C (DG.read i) (DN.const _ _) (DG.const _ _))).val
  let r (u) := Network.pack Q (F u)
  have m : Internal r := fun {_ _ u} p => Network.packD Q (φ:=fun z => F (u z)) (fun _ => t _)
    (d (putD C (DG.read (DF.here _)) (DN.const _ _) p.up.up))
  have e (u) (x : Point C.H) : Q.get (r u) x.v = φ (put C x k u) := by
    rw [show r u = Network.pack Q (F u) from rfl,Network.at_pack Q (φ:=F u) (t u) x.mem]
    simp only [F,Point.read_v]
  have y (u) (_ : part G I u) : Compatible u (r u) := by
    intro j s
    apply Q.ext
    intro i p
    let x : Point C.H := ⟨i,p⟩
    rw [Q.repeat_at p,Q.one p,e u x]
    exact l k v _ j (by rw [read_put,ite_eq_left rfl];exact s)
  obtain ⟨q,p⟩ := Summands.assign a Q.swap b (φ:=r) m y
  let row (x : Point C.H) : Arrow G D :=
    ⟨fun u => Q.get (q.val u) x.v,fun z => Q.df (q.df z) (DF.const _ _),
      fun u w => by rw [q.times,Q.times x.mem]⟩
  exact ⟨⟨row,fun x u => Q.df (q.df u) x.val,
    fun x u i => by change Q.get (q.val u) x.v = _;rw [p u i,e]⟩⟩

end Expand
end Interval
end IU1636.Relative
