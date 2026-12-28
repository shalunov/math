import TorsionPairsTorsion1636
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
namespace TorsionPairs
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
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
open Truncation (Forms Quiet)
variable {Y' : GroupCode V} {C₁ : Cube Y' V.omega} {P₄ : Presentation V D.carrier}
  {Q₁ : Presentation V Y'.carrier} {D₁ : Factorial V} {F₁ : Forms Y' D}
open Residue (read readD)
variable {c : V.obj} {D₂ : Factorial V} {s : V.obj}
open Stitch (Late)
variable {y₁ y₂ : Point C₁.H}

variable (S₁ : Series D₁ F₁ C₁)
def Totals (w : Bilinear C₁.H C₁.H D) :=
  ∀ n : V.N, ∀ x y, power x (D₁.val n) = 1 → power y (D₁.val n) = 1 →
    w.val x y = S₁.val n x y

theorem sum (d : Abelian D) (v : Divisible D) :
    ∃ w : Bilinear C₁.H C₁.H D, Totals S₁ w := by
  obtain ⟨E⟩ := cube d V.omega
  obtain ⟨q,h⟩ := IntegralForms.average E d v
  let t (x y : Point C₁.H) (i) := (S₁.val (N.read V i) x y).v
  have i (x y) : InternalFn V (t x y) := fun j =>
    (S₁.df (DN.read j) (DG.const _ _) (DG.const _ _)).val
  let p (x y : Point C₁.H) : Point E.H :=
    ⟨vec V V.omega (t x y),(E.carrier _).mpr (vector (i x y) (fun _ _ => Point.mem _))⟩
  have b (n : V.N) (x y) : E.get (p x y) n.val = S₁.val n x y := by
    apply Point.ext
    rw [Cube.get,point_v (E.map _) n.nat,ev_map (E.map _) n.nat]
    change V.app (vec V V.omega (t x y)) n.val = _
    rw [Interval.value (i x y) n.nat]
    simp only [t,N.read_val]
  refine ⟨⟨fun x y => q.val (p x y),?_,?_,?_⟩,?_⟩
  · intro _ _ x y a c
    exact q.df (vectorsDF (φ:=fun z => t (x z) (y z)) (fun _ => i _ _)
      (S₁.df (DN.read (DF.here _)) a.up.up c.up.up).val)
  · intro x y z
    rw [←q.times]
    apply congrArg q.val
    apply E.ext
    intro j e
    let n : V.N := ⟨j,e⟩
    change E.get _ n.val = E.get _ n.val
    rw [E.times n.nat,b,b,b,S₁.left d]
  · intro x y z
    rw [←q.times]
    apply congrArg q.val
    apply E.ext
    intro j e
    let n : V.N := ⟨j,e⟩
    change E.get _ n.val = E.get _ n.val
    rw [E.times n.nat,b,b,b,S₁.right d]
  intro n x y a c
  exact h _ _ (Late.mono (holds S₁ a c) (fun j k => (b j _ _).trans k))

theorem realize (h : Truncation.Reads F₁) (d : Abelian D)
    (v : Divisible D) (a : Abelian G) (b : Abelian H)
    (l : V.AtMost G.carrier (V.power V.omega)) (m : V.AtMost H.carrier (V.power V.omega))
    {t : Bilinear C₁.H C₁.H D} (e : Totals S₁ t) (w : Bilinear G H D) :
    ∃ (q : Arrow G C₁.H) (r : Arrow H C₁.H), ∀ x y, Tor x → Tor y →
      t.val (q.val x) (r.val y) = w.val x y := by
  obtain ⟨s,c,u⟩ := sequence D₁ h d v a b l m w
  obtain ⟨q,r,j⟩ := paired C₁ u
  refine ⟨q,r,?_⟩
  intro x y ax by'
  obtain ⟨i,p,o⟩ := Late.now (Late.both (killed D₁ ax) (killed D₁ by'))
  have k := (u.2 i).1.2.2 x y p o
  have g : eval D (V.ev s i.val) x y * S₁.val i (q.val x) (r.val y) = w.val x y := by
    refine N.ind (P:=fun n => eval D (V.ev s n.val) x y * S₁.val n (q.val x) (r.val y)
      = w.val x y) ?_ ?_ ?_ i
    · exact IU16410.DP.eqG ((evalD ((DF.const _ s).ev (DN.read (DF.input _)))
        (DG.const _ _) (DG.const _ _)).mul
        (S₁.df (DN.read (DF.input _)) (DG.const _ _) (DG.const _ _))) (DG.const _ _)
    · rw [S₁.start,mul_one];exact u.1 x y
    intro n f
    rw [j,S₁.step,d (S₁.val n _ _),mul_assoc,inv_mul_cancel_left,f]
  rw [k,one_mul] at g
  exact (e i _ _ (by rw [←q.pow,p,q.one]) (by rw [←r.pow,o,r.one])).trans g
end TorsionPairs
end Interval
end IU1636.Relative
