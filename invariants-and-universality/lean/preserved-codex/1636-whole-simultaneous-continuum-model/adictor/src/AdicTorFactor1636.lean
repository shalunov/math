import AdicTorWitness1636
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
namespace AdicTor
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
open Adic (Data Completion Coherent SequenceD)
variable {F : Factorial V} {R : Presentation V D.carrier}
variable {L : Completion F P₁} {d : Data P₁} {a b c : Point L.H}
variable {A₀ : Restriction (Tor (G:=L.H)) H} {B : Presentation V H.carrier}
variable {w : Bilinear G G D} {p q : Point H}
open Stitch (Late)
open TorsionPairs (killed killed_later)

theorem replace {x' : Point G} {y' : Point H} {y : Point H} (v : Bilinear G H D)
    (a : Cong n x x') (b : Cong n y y') (c : power y n = 1) (e : power x' n = 1) :
    v.val x y = v.val x' y' := (change_left v a c).trans (change_right v e b)

variable {r : Restriction (Tor (G:=L.H)) H}
variable {X Y S : GroupCode V}

theorem factor (E : Result L d w r) (h : All X) (k : All Y)
    (u : Envelope.Tower X S F) (v : Envelope.Tower Y S F)
    (p q : Arrow S G) (s : Arrow X H) (t : Arrow Y H)
    (i : Realizes L r u p s) (j : Realizes L r v q t)
    (b : Bilinear X Y D)
    (a : ∀ x y, w.val (p.val x) (q.val y) = b.val (u.out.val x) (v.out.val y)) (x y) :
    (bilinear E).val (s.val x) (t.val y) = b.val x y := by
  obtain ⟨n,c,e⟩ := Late.now (Late.both (killed F (h x)) (killed F (k y)))
  obtain ⟨z,az,bz,dz⟩ := i x n c
  obtain ⟨l,al,bl,dl⟩ := j y n e
  have f : power (r.val (s.val x)) (F.val n) = 1 := by
    rw [←r.toArrow.pow,←s.pow,c,s.one,r.toArrow.one]
  have g : power (r.val (t.val y)) (F.val n) = 1 := by
    rw [←r.toArrow.pow,←t.pow,e,t.one,r.toArrow.one]
  change E.val _ _ = _
  rw [E.fixed _ _ n f g]
  have u₁ := Cong.trans d.abelian (trunc_mod L d _ _ (F.val n)).symm dz
  have u₂ := Cong.trans d.abelian (trunc_mod L d _ _ (F.val n)).symm dl
  exact (replace w u₁ u₂ (trunc_power L d _ _ (F.pos _) g) (by rw [←p.pow,az,p.one])).trans
    ((a z l).trans (replace b bz bl e (by rw [←u.out.pow,az,u.out.one])).symm)

end AdicTor
end Interval
end IU1636.Relative
