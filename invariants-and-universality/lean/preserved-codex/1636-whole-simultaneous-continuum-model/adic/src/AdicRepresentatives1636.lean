import EnvelopeTower1636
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

open Envelope (rep repD)
def Canonical (G : GroupCode V) (n : V.N) (l : V.obj) :=
  rep G l (1 : Point G) = 1 ∧ (∀ x : Point G, Cong n x (rep G l x)) ∧
  ∀ x y : Point G, Cong n x y → rep G l x = rep G l y

theorem canonicalD {k : 𝒳 → V.N} {l : 𝒳 → V.obj} (d : DN 𝒞 k) (a : DF 𝒞 l) :
    DP 𝒞 (fun t => Canonical G (k t) (l t)) := by
  apply DP.both (IU16410.DP.eqG (repD a (DG.const _ _)) (DG.const _ _))
  apply DP.both
  · apply IU16410.DP.allG
    exact congD d.up (DG.read (DF.here _)) (repD a.up (DG.read (DF.here _)))
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  exact (congD d.up.up (DG.read DF.here1) (DG.read (DF.here _))).imp
    (IU16410.DP.eqG (repD a.up.up (DG.read DF.here1)) (repD a.up.up (DG.read (DF.here _))))

theorem canonical (g : Abelian G) (n : V.N) :
    ∃ f, V.Map f G.carrier G.carrier ∧ Canonical G n f := by
  obtain ⟨H,q,_⟩ := Residue.quotient g n
  let p (x : Point G) := q.sectionAt (q.val x) * (q.sectionAt 1)⁻¹
  obtain ⟨f,h,t⟩ := V.func G.carrier G.carrier (fun x => (p (Point.read G x)).v)
    ((q.lift_df (q.df (DG.read (DF.input V)))).mul (DG.const _ _)).val
    (fun _ _ => Point.mem _)
  have e (x : Point G) : rep G f x = p x := by
    rw [rep,t _ x.mem,Point.read_v,Point.read_v]
  refine ⟨f,h,?_,?_,?_⟩
  · rw [e]
    unfold p
    rw [q.toArrow.one,mul_inv_cancel]
  · intro x
    rw [Cong.iff q,e]
    unfold p
    rw [q.times,q.toArrow.inverse,q.back,q.back,inv_one,mul_one]
  intro x y k
  rw [e,e]
  unfold p
  rw [(Cong.iff q).mp k]

end Adic
end Interval
end IU1636.Relative
