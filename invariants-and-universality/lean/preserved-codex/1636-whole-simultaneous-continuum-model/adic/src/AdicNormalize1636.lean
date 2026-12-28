import AdicKernel1636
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
namespace Adic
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
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Envelope (Cong congD)
open Normalized (Regular Internal)
variable {F : Factorial V} {B : Sparse.Sum G I} {P : Presentation V I}
  {Q : Presentation V B.H.carrier} {C : Cube G V.omega} {W : Presentation V C.H.carrier}
open Heisenberg (BorelSet)
variable {r : Restriction (Threads F C) H}

theorem coherent_transport (g : Abelian G) {x y : V.N → Point G} (a : Coherent F x)
    (h : ∀ i, Cong (F.val i) (x i) (y i)) : Coherent F y := by
  intro i
  exact Cong.trans g (h i).symm (Cong.trans g (a i) (Cong.down ⟨i.next,F.step i⟩ (h i.next)))

variable (d : Data P₁) (r : Restriction (Threads F C) H)

def residue (x : Point H) (i : V.N) := d.selector.cut (F.val i) (atN C (r.val x) i)

theorem residueD (x : Point H) : SequenceD (residue d r x) :=
  fun k => d.selector.df (F.df k) (C.df (DG.const _ _) k)

def normalize (x : Point H) := Point.read H (assemble C (residue d r x)).v

theorem normalizeD : Internal (normalize d r) := by
  intro _ _ α x
  exact DG.read (assembleD C (φ:=fun t => residue d r (α t)) (fun t => residueD d r (α t))
    (fun i => d.selector.df (F.df i) (C.df (r.df x.up.up) i))).val

theorem at_norm (x : Point H) (i : V.N) :
    atN C (r.val (normalize d r x)) i = residue d r x i := by
  have t : Threads F C (assemble C (residue d r x)) := by
    refine coherent_transport d.abelian (x:=atN C (r.val x)) (y:=atN C (assemble C (residue d r x))) (r.mem x) ?_
    intro j
    rw [at_assemble _ (residueD d r x)]
    exact d.selector.same _ _
  unfold normalize
  rw [r.back t,at_assemble _ (residueD d r x)]

theorem quotient_norm (q : Cosets.Quot (Kernel r) D) (x : Point H) :
    q.val x = q.val (normalize d r x) := by
  apply (same r q _ _).mpr
  intro i
  rw [at_norm]
  exact d.selector.same _ _

theorem unique_norm (q : Cosets.Quot (Kernel r) D) (x y : Point H)
    (a : q.val x = q.val y) : normalize d r x = normalize d r y := by
  apply r.inj
  apply C.ext
  intro i h
  let j : V.N := ⟨i,h⟩
  change atN C (r.val (normalize d r x)) j = atN C (r.val (normalize d r y)) j
  rw [at_norm,at_norm]
  exact d.selector.constant _ _ _ ((same r q _ _).mp a j)

end Adic
end Interval
end IU1636.Relative
