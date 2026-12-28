import TruncationAgreement1636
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
namespace Truncation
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
open Residue (multiples)
open Summands (Compatible)
variable {q' : Cosets.Quot (multiples G (n'*n')) H} {b : Point H}

variable {r : Arrow G G} {s : Arrow H H}

theorem pair (p : Near D n' r) (q : Near D n' s) (w : Bilinear G H D)
    (x : Point G) (y : Point H) (a : power x n' = 1) (b : power y n' = 1) :
    w.val (r.val x) (s.val y) = w.val x y := by
  have e (z : Point H) (l : power z n' = 1) (u : Point G) : power (w.val u z) n' = 1 :=
    ((Residue.right w u).pow z n').symm.trans
      ((congrArg (Residue.right w u).val l).trans (Residue.right w u).one)
  have f (u : Point H) : power (w.val x u) n' = 1 :=
    ((Residue.left w u).pow x n').symm.trans
      ((congrArg (Residue.left w u).val a).trans (Residue.left w u).one)
  exact (p (Residue.left w (s.val y)) (e _ (by rw [←s.pow,b,s.one])) x a).trans
    (q (Residue.right w x) f y b)

def Quiet (n : V.N) (w : Bilinear G H D) :=
  ∀ x y, power x n = 1 → power y n = 1 → w.val x y = 1

def pull (w : Bilinear G H D) (p : Arrow T' G) (q : Arrow W' H) : Bilinear T' W' D where
  val x y := w.val (p.val x) (q.val y)
  df x y := w.df (p.df x) (q.df y)
  left x y z := by rw [p.times,w.left]
  right x y z := by rw [q.times,w.right]

theorem quiet (p : Arrow T' G) (q : Arrow W' H) (a : Quiet i' w') :
    Quiet i' (pull w' p q) := by
  intro x y h k
  exact a _ _ (by rw [←p.pow,h,p.one]) (by rw [←q.pow,k,q.one])

theorem one_side (a : Abelian G) (d : Abelian D) (v : Divisible D) (u : 0 < n') :
    ∃ (L : GroupCode V) (q : Arrow G L) (p : Arrow L G),
      Abelian L ∧ V.AtMost L.carrier G.carrier ∧ Summands.Bounded L ∧
      Near D n' (Summands.compose q p) := by
  obtain ⟨H,q,g,h,e⟩ := Residue.quotient a (n'*n')
  obtain ⟨I,s⟩ := bounded_group g (mul_pos u u) e
  obtain ⟨p,t⟩ := Truncation.choose q a g e s
  exact ⟨_,q.toArrow,p,g,h,⟨_,mul_pos u u,e⟩,fun f l => agree q p g d v u f l s t⟩

theorem step (a : Abelian G) (b : Abelian H) (d : Abelian D) (v : Divisible D)
    (u : 0 < n') (w : Bilinear G H D) (t : Quiet i' w) :
    ∃ (L M : GroupCode V) (p : Arrow G L) (q : Arrow H M) (z : Bilinear L M D),
      Abelian L ∧ Abelian M ∧ V.AtMost L.carrier G.carrier ∧ V.AtMost M.carrier H.carrier ∧
      Summands.Bounded L ∧ Summands.Bounded M ∧ Quiet i' z ∧
      ∀ x y, power x n' = 1 → power y n' = 1 → z.val (p.val x) (q.val y) = w.val x y := by
  obtain ⟨L,p,r,g,l,k,y⟩ := one_side a d v u
  obtain ⟨M,q,s,h,m,j,z⟩ := one_side b d v u
  exact ⟨_,_,p,q,pull w r s,g,h,l,m,k,j,quiet _ _ t,pair y z w⟩

end Truncation
end Interval
end IU1636.Relative
