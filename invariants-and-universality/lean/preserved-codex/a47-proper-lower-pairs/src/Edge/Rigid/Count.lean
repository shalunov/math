import Edge.Rigid.Gaps
import Directed.PairCells
import Directed.JointCut
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge.Rigid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w q r x y z : N M} {a b c f o : Fn M}
variable {p p' : Γ → N M}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
open Directed.Product Directed.Product.Letter Directed.Product.PrimeRow
set_option maxHeartbeats 75000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor
variable {T : N M → N M → N M} {u v : Fn M} {B R Z : Real M}
variable {P Q : N M}
variable {U V W : Γ → M.obj} {I₁ I₂ I₃ I₄ I₅ I₆ : Γ → N M}

open Directed.Design
open RR.Internal.Reading
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic)
variable {X Y E O L : Real M} {α : Fn M}
variable {x₀ y₀ z₀ : Γ → Real M}
set_option maxHeartbeats 300000

def selectIx (n : N M) (f : Fn M) (x : N M) := x < n ∧ 0 < f x

def selectPair (n : N M) (F : N M → Fn M) :=
  pile n (fun x => selectIx n (F x))

theorem ixDef (h : Inside f) (n : N M) : LocalPred M (selectIx n f) :=
  fun i => (i.lt (Num.const n)).and ((Num.const 0).lt ((FnV.fixed h).call i))

theorem ixCard (h : Inside f) (a : ∀ x, f x ≤ 1) (n : N M) :
    Card (selectIx n f) (sigma n f) := by
  have p := pile_card (n:=n) (R:=fun x y => y < f x)
    (fun i j => j.lt ((FnV.fixed h).call i)) h (fun _ _ => segment_card _)
  have z (x i : N M) (u : i < f x) : i = 0 :=
    anti (ltS.mp (tll u (a x))) (zle _)
  apply p.map (f:=lo) (graph_exists (Num.norm (V.root M)).lo)
  · rintro _ _ ⟨x,i,_,s,rfl⟩ ⟨y,j,_,t,rfl⟩ e
    rw [lo_cp,lo_cp] at e
    rw [z x i s,z y j t,e]
  intro x
  constructor
  · rintro ⟨a,b⟩
    exact ⟨_,⟨x,0,a,b,rfl⟩,lo_cp _ _⟩
  rintro ⟨_,⟨y,i,l,s,rfl⟩,rfl⟩
  rw [lo_cp]
  exact ⟨l,llt (zle _) s⟩

theorem pairDef (h : Matrix F) (n : N M) : LocalPred M (selectPair n F) :=
  fun i => pileD (R:=fun x => selectIx n (F x))
    (fun x y => (y.lt (Num.const _)).and ((Num.const _).lt (h x y))) (Num.const n) i

theorem pairCard (h : Matrix F) (a : ∀ x y, F x y ≤ 1) (n : N M) :
    Card (selectPair n F) (totalMat n n F) :=
  pile_card (R:=fun x => selectIx n (F x))
    (fun x y => (y.lt (Num.const _)).and ((Num.const _).lt (h x y))) (h.total n)
    (fun i _ => ixCard (h.row _) (a i) n)

structure Tickets (n : N M) where
  depth : N M
  width : N M
  fits : times (S (S width)) n ≤ pow depth
  pos : 0 < width
  cost : pow depth ≤ 2 * (width * n)

theorem ticket_exists (v : 0 < n) : Nonempty (Tickets n) := by
  obtain ⟨t,w,z,h,b,c⟩ := Directed.Product.precision v 1
  have q : pow t ≤ 2*(w*n) := by
    change stretch z (S 0) ≤ pow t at c
    rw [stretch_s,stretch_zero,←b] at c
    rw [←b]
    have e := monoL (times w n) c
    apply pad _ _ _ e
    simp only [mul_eq,plus_eq];grind only
  have p : 0 < w := by
    apply (zle _).resolve_left
    intro f
    have g := tll (pow_pos _) q
    rw [←f,←mul_eq 0 n,times0,←mul_eq,times_comm,times0] at g
    exact ir _ g
  exact ⟨⟨t,w,h,p,q⟩⟩

end Edge.Rigid
