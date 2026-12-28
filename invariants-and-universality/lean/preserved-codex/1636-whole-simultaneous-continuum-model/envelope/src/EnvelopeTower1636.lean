import EnvelopeIterate1636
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
namespace Envelope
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
open Basic Summands
open Heisenberg (Twist null row col both row_eq col_eq)
variable {Z' : Resolution.Integers V} {A' : Alphabet V} {B' : Sparse.Sum H I}
variable {u : Section G H} {U' : Foundation G} {J' : Partial u U'}

structure Tower (G H : GroupCode V) (F : Factorial V) where
  out : Arrow H G
  val : Point G → V.N → Point H
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point G} {i : 𝒳 → V.N},
    DG 𝒞 x → DN 𝒞 i → DG 𝒞 (fun t => val (x t) (i t))
  agree : ∀ x i, Cong (F.val i) (val x i) (val x i.next)
  times : ∀ x y i, Cong (F.val i) (val (x*y) i) (val x i * val y i)
  back : ∀ x i, Cong (F.val i) x (out.val (val x i))

theorem tower (g : Abelian G) (h : Abelian H) (F : Factorial V) (r : Section G H) :
    Nonempty (Tower G H F) := by
  obtain ⟨U⟩ := foundation g
  obtain ⟨J⟩ := partial_section g h r U
  obtain ⟨X,v⟩ := V.map_space G.carrier H.carrier
  obtain ⟨f,u,_⟩ := V.func G.carrier H.carrier (fun _ => (1 : Point H).v)
    (DF.const _ _) (fun _ _ => Point.mem _)
  obtain ⟨s,_,_,k⟩ := dependent (P:=fun i => Reduced J (F.val i))
    (T:=fun i => Agrees G H (F.val i))
    (fun d => reducedD J (F.df d)) (fun d => agreesD (F.df d)) ((v _).mpr u)
    (by rw [F.zero];exact trivial_reduction _ _) (fun i _ a => by
      obtain ⟨l,m,w⟩ := refine_step g h a (F.pos i.next) ⟨i.next,F.step i⟩
      exact ⟨l,(v _).mpr m,w⟩)
  exact ⟨⟨r.out,fun x i => rep H (V.ev s i.val) x,
    fun x i => repD ((DF.const _ _).ev i) x,fun x i => (k i).2 x,
    fun x y i => (k i).1.1 x y,fun x i => (k i).1.2.1 x⟩⟩

theorem coordinates (F : Factorial V) (X : V.obj) :
    ∃ H : GroupCode V, Abelian H ∧ V.AtMost H.carrier V.omega ∧
      ∀ B : Sparse.Sum H X, ∀ G : GroupCode V, Abelian G → V.AtMost G.carrier X →
        Nonempty (Tower G B.H F) := by
  obtain ⟨H,h,c,t⟩ := alphabet V
  refine ⟨H,h,c,fun B G g a => ?_⟩
  obtain ⟨r⟩ := section_of_sum B g (t G g) a
  exact tower g B.abelian F r

theorem torsion_coordinates (F : Factorial V) (A : Alphabet V)
    (B : Sparse.Sum A.L X) (g : Abelian G) (h : All G) (a : V.AtMost G.carrier X) :
    Nonempty (Tower G B.H F) := by
  obtain ⟨r⟩ := section_of_sum B g (torsion_letters A h) a
  exact tower g B.abelian F r

end Envelope
end Interval
end IU1636.Relative
