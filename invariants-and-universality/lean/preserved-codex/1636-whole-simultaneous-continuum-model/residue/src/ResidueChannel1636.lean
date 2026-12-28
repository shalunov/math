import ResidueQuotient1636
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
namespace Residue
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
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}

def Represents (w : Bilinear G G D) :=
  ∀ H K : GroupCode V, Abelian H → Abelian K →
    V.AtMost H.carrier (V.power V.omega) → V.AtMost K.carrier (V.power V.omega) →
    ∀ n : V.N, 0 < n → ∀ v : Bilinear H K D, (∀ x y, power (v.val x y) n = 1) →
      ∃ (p : Arrow H G) (q : Arrow K G),
        (∀ x, power (p.val x) n = 1) ∧ (∀ y, power (q.val y) n = 1) ∧
        (∀ x, p.val x = 1 ↔ multiples H n x) ∧ (∀ y, q.val y = 1 ↔ multiples K n y) ∧
        ∀ x y, w.val (p.val x) (q.val y) = v.val x y

theorem channel {w : Bilinear G G D} (a : Summands.Universal w) : Represents w := by
  intro H K h k b c n u v e
  obtain ⟨X,q,g,s,i⟩ := quotient h n
  obtain ⟨Y,r,t,l,j⟩ := quotient k n
  obtain ⟨z,p⟩ := descend q r v e
  obtain ⟨f,y,fi,yi,m⟩ := a X Y g t ⟨_,u,i⟩ ⟨_,u,j⟩
    (IU16410.ZFCModel.trans s b) (IU16410.ZFCModel.trans l c) z
  refine ⟨Summands.compose q.toArrow f,Summands.compose r.toArrow y,?_,?_,?_,?_,
    fun x y => (m _ _).trans (p x y)⟩
  · intro x
    change power (f.val (q.val x)) n = 1
    rw [←f.pow,i,f.one]
  · intro x
    change power (y.val (r.val x)) n = 1
    rw [←y.pow,j,y.one]
  · intro x
    change f.val (q.val x) = 1 ↔ _
    rw [←f.one,fi.eq_iff,q.kernel]
  intro x
  change y.val (r.val x) = 1 ↔ _
  rw [←y.one,yi.eq_iff,r.kernel]

variable (C' : Cube D V.omega)

def Bound (x : Point C'.H) := ∀ i : V.N, power (C'.get x i.val) i.next = 1
theorem sub : Cyclic.Group (Bound C') := by
  refine ⟨?_,?_,?_,?_⟩
  · intro _ ctx _ h
    apply DP.allN
    have i := DN.read (DF.here ctx)
    exact IU16410.DP.eqG (internal_power (C'.df h.up i) i.next) (DG.const _ _)
  · intro i
    rw [C'.one i.nat,Exponents.unit]
  · intro x y a b i
    have c := congrArg (fun z => C'.get z i.val) (C'.swap x y)
    rw [C'.times i.nat,C'.times i.nat] at c
    rw [C'.times i.nat,prod c,a,b,one_mul]
  intro x h i
  rw [C'.inverse i.nat,Exponents.inv,h,inv_one]

structure Box (G : GroupCode V) where
  C : Cube G V.omega
  H : GroupCode V
  r : Restriction (Bound C) H

theorem box (g : Abelian G) : Nonempty (Box G) := by
  obtain ⟨C⟩ := Exponents.cube g V.omega
  obtain ⟨H,⟨r⟩⟩ := Cosets.restrict (sub C)
  exact ⟨⟨C,H,r⟩⟩

end Residue
end Interval
end IU1636.Relative
