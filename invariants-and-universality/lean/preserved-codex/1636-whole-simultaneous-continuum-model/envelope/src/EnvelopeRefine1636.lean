import EnvelopeConstraint1636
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

def Agrees (G H : GroupCode V) (m : V.N) (f l : V.obj) :=
  ∀ x : Point G, Cong m (rep H f x) (rep H l x)

theorem agreesD {k : 𝒳 → V.N} {p l : 𝒳 → V.obj} (d : DN 𝒞 k) (a : DF 𝒞 p) (b : DF 𝒞 l) :
    DP 𝒞 (fun t => Agrees G H (k t) (p t) (l t)) := by
  apply IU16410.DP.allG
  exact congD d.up (repD a.up (DG.read (DF.here _))) (repD b.up (DG.read (DF.here _)))

theorem refine_step (g : Abelian G) (h : Abelian H) (a : Reduced J' m f) (p : 0 < n) (d : m ∣ n) :
    ∃ l, V.Map l G.carrier H.carrier ∧ Reduced J' n l ∧ Agrees G H m f l := by
  obtain ⟨D,q,b,_,e⟩ := Residue.quotient h n
  obtain ⟨t,c,w⟩ := lift_bounded g b p e constraintD (constraint_group g h a)
    (constraint_total a) (prescribe g p J' q) (constraint_extends h d a)
  obtain ⟨l,v,z⟩ := V.func G.carrier H.carrier
    (fun i => (q.sectionAt (t.val (Point.read G i))).v)
    (q.lift_df (t.df (DG.read (DF.input V)))).val (fun _ _ => Point.mem _)
  have k (x : Point G) : q.val (rep H l x) = t.val x := by
    rw [rep,z _ x.mem,Point.read_v,Point.read_v,q.back]
  have r (x : Point G) : Cong n x (u.out.val (rep H l x)) ∧
      Cong m (rep H f x) (rep H l x) := by
    obtain ⟨s,j,o,i⟩ := w x
    have l := (Cong.iff q).mpr (j.trans (k x).symm)
    exact ⟨Cong.trans g o (Cong.map u.out l),Cong.trans h i (Cong.down d l)⟩
  refine ⟨l,v,⟨?_,fun x => (r x).1,?_⟩,fun x => (r x).2⟩
  · intro x y
    rw [Cong.iff q,q.times,k,k,k,t.times]
  intro s j
  rw [Cong.iff q,k]
  exact c _ _ ⟨U'.inside _ (J'.sub _ _ j).1,s,j,Cong.refl _ _,rfl⟩

end Envelope
end Interval
end IU1636.Relative
