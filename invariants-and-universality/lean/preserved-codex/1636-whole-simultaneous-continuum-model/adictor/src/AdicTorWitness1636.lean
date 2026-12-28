import AdicTorBorel1636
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

variable {r : Restriction (Tor (G:=L.H)) H}
variable {X Y : GroupCode V} {P : Presentation V Y.carrier}
variable (L : Completion F P₁) (r : Restriction (Tor (G:=L.H)) H)

def Realizes (t : Envelope.Tower X Y F) (p : Arrow Y G) (q : Arrow X H) :=
  ∀ x i, power x (F.val i) = 1 → ∃ z : Point Y,
    power z (F.val i) = 1 ∧ Cong (F.val i) x (t.out.val z) ∧
      Cong (F.val i) (L.val (r.val (q.val x)) i) (p.val z)

theorem along (g : Abelian G) (h : Abelian X) (a : All X)
    (M : Completion F P) (m : Data P) (t : Envelope.Tower X Y F) (p : Arrow Y G) :
    ∃ q : Arrow X H, Realizes L r t p q := by
  obtain ⟨v,k⟩ := AdicForms.exists_along L t p g
  let u (x) := Point.read H (v.val x).v
  have e (x) : r.val (u x) = v.val x := r.back (TorsionPairs.tor_map v (a x))
  let q : Arrow X H :=
    ⟨u,fun x => DG.read (v.df x).val,fun x y => r.inj (by rw [r.times,e,e,e,v.times])⟩
  refine ⟨q,?_⟩
  intro x i b
  let s := M.lift m.abelian t
  let z := trunc M m (s.val x) i (F.val i)
  have l : power (s.val x) (F.val i) = 1 := by rw [←s.pow,b,s.one]
  have f := trunc_mod M m (s.val x) i (F.val i)
  have j : Cong (F.val i) (M.val (s.val x) i) (t.val x i) :=
    M.reduction (φ:=t.val x) (fun i => t.df (DG.const _ x) i) (t.agree x) i
  have c : Cong (F.val i) (t.val x i) z := Cong.trans m.abelian j.symm f
  refine ⟨z,trunc_power M m _ _ (F.pos _) l,
    Cong.trans h (t.back _ _) (Cong.map t.out c),?_⟩
  change Cong _ (L.val (r.val (u x)) i) _
  rw [e]
  exact Cong.trans g (k _ _) (Cong.map p c)

end AdicTor
end Interval
end IU1636.Relative
