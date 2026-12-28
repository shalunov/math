import RationalHost1636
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
namespace Rational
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
open TorsionPairs (Tor tor)
variable {B' : Sparse.Sum G I} {p' : Presentation V D.carrier} {i₁ i₂ i₃ : V.N}

theorem descend (q : Cosets.Quot K' T') (w : Bilinear G H D)
    (h : ∀ x y, K' x → w.val x y = 1) :
    ∃ v : Bilinear T' H D, ∀ x y, v.val (q.val x) y = w.val x y := by
  let F x y := w.val (q.sectionAt x) y
  have t (x y) : F (q.val x) y = w.val x y := by
    have b := h _ y ((q.eq_iff _ _).mp (q.back (q.val x)))
    let p := Residue.left w y
    change p.val (_ * x⁻¹) = 1 at b
    rw [p.times,p.inverse,mul_inv_eq_one] at b
    exact b
  refine ⟨⟨F,fun a b => w.df (q.lift_df a) b,?_,fun _ => w.right _⟩,t⟩
  intro x y z
  obtain ⟨x,rfl⟩ := q.onto x
  obtain ⟨y,rfl⟩ := q.onto y
  rw [←q.times,t,t,t,w.left]

def Vanishes (w : Bilinear G H D) :=
  ∀ x y, Tor x ∨ Tor y → w.val x y = 1

theorem final_part {t : Bilinear T' T' D} (u : Universal t)
    (a : Abelian G) (b : Abelian H)
    (l : V.AtMost G.carrier (V.power V.omega)) (m : V.AtMost H.carrier (V.power V.omega))
    (w : Bilinear G H D) (h : Vanishes w) :
    ∃ (p : Arrow G T') (q : Arrow H T'), (∀ x, p.val x = 1 ↔ Tor x) ∧
      (∀ y, q.val y = 1 ↔ Tor y) ∧ ∀ x y, t.val (p.val x) (q.val y) = w.val x y := by
  obtain ⟨A,f,i,j,k⟩ := quotient a
  obtain ⟨B,g,r,s,o⟩ := quotient b
  obtain ⟨z,e⟩ := descend f w (fun _ _ v => h _ _ (.inl v))
  obtain ⟨v,c⟩ := descend g (flip z) (by
    intro y x n
    obtain ⟨x,rfl⟩ := f.onto x
    exact (e x y).trans (h _ _ (.inr n)))
  obtain ⟨p,q,d,y,b⟩ := u A B i r k o (IU16410.ZFCModel.trans j l)
    (IU16410.ZFCModel.trans s m) (flip v)
  refine ⟨Summands.compose f.toArrow p,Summands.compose g.toArrow q,?_,?_,?_⟩
  · intro x
    change p.val (f.val x) = 1 ↔ _
    rw [←p.one,d.eq_iff,f.kernel]
  · intro x
    change q.val (g.val x) = 1 ↔ _
    rw [←q.one,y.eq_iff,g.kernel]
  exact fun x y => (b _ _).trans ((c y (f.val x)).trans (e x y))

theorem clear_output (c : Clear D) (w : Bilinear G H D) : Vanishes w := by
  rintro x y (a|b)
  · exact c _ (TorsionPairs.tor_map (Residue.left w y) a)
  exact c _ (TorsionPairs.tor_map (Residue.right w x) b)
end Rational
end Interval
end IU1636.Relative
