import TailTransfer1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Glass
open Tail (Book)
open Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
open IU1634.Syntax.LMSW (Square)

variable {U I N D E M w u' i' j' : V.obj}

open IU16410 (FiniteSet)

abbrev row (V : ZFCModel.{0}) (n m x y : V.obj) := V.ordered (V.ordered n m) (V.ordered x y)
abbrev entry (V : ZFCModel.{0}) (S n m x y : V.obj) := V.mem (row V n m x y) S
abbrev bit (V : ZFCModel.{0}) (C x k v : V.obj) := V.atPair C (V.ordered x k) v
abbrev record (V : ZFCModel.{0}) (C O H : V.obj) := V.ordered C (V.ordered O H)
abbrev grid (V : ZFCModel.{0}) (p : V.obj) := π₀ V p
abbrev opens (V : ZFCModel.{0}) (p : V.obj) := π₀ V (π₁ V p)
abbrev bans (V : ZFCModel.{0}) (p : V.obj) := π₁ V (π₁ V p)

def ListOf (V : ZFCModel.{0}) (K R : V.obj) :=
  FiniteSet V R ∧ ∀ t, V.mem t R → ∃ n m x y,
    V.mem n V.omega ∧ V.mem m V.omega ∧ V.mem x K ∧ V.mem y K ∧ t = row V n m x y

theorem ListOf.read (a : ListOf V K R) (u : entry V R n m x y) :
    V.mem n V.omega ∧ V.mem m V.omega ∧ V.mem x K ∧ V.mem y K := by
  obtain ⟨_,_,_,_,i,j,k,l,e⟩ := a.2 _ u
  obtain ⟨r,t⟩ := ordered_inj (M:=V) e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) r
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) t
  exact ⟨i,j,k,l⟩

theorem lists (i : V.InfiniteCard K) :
    ∃ L, V.AtMost L K ∧ ∀ R, V.mem R L ↔ ListOf V K R := by
  obtain ⟨Y,y⟩ := V.cartesian V.omega V.omega
  obtain ⟨B,b⟩ := V.cartesian K K
  obtain ⟨Z,z⟩ := V.cartesian Y B
  have d := sub_bound (inf_sub i)
  obtain ⟨L,a,l⟩ := finite_subsets i (product_low z i (product_low y i d d) (square i b))
  refine ⟨_,a,?_⟩
  intro R
  rw [l]
  constructor
  · rintro ⟨s,h⟩
    refine ⟨h,?_⟩
    intro t ht
    obtain ⟨_,_,w,u,rfl⟩ := (z _).mp (s _ ht)
    obtain ⟨_,_,j,k,rfl⟩ := (y _).mp w
    obtain ⟨_,_,m,n,rfl⟩ := (b _).mp u
    exact ⟨_,_,_,_,j,k,m,n,rfl⟩
  rintro ⟨h,s⟩
  refine ⟨?_,h⟩
  intro t ht
  obtain ⟨_,_,_,_,a,b',c,d,rfl⟩ := s _ ht
  exact pair_of z (pair_of y a b') (pair_of b c d)

def Form (V : ZFCModel.{0}) (X p : V.obj) :=
  p = record V (grid V p) (opens V p) (bans V p) ∧ Partial V X V.omega (grid V p) ∧
    ListOf V V.omega (opens V p) ∧ ListOf V V.omegaTwo (bans V p)

theorem form_rec (c : Partial V X V.omega C) (o : ListOf V V.omega O)
    (b : ListOf V V.omegaTwo H) : Form V X (record V C O H) := by
  simp only [Form,grid,opens,bans,record,π₀_pair,π₁_pair]
  exact ⟨trivial,c,o,b⟩

theorem forms (x : V.Product V.omegaTwo V.omega X) :
    ∃ A, V.AtMost A V.omegaTwo ∧ ∀ p, V.mem p A ↔ Form V X p := by
  have i := inf_two V
  have w := sub_bound (inf_sub i)
  obtain ⟨C,c,k⟩ := grid_size i (product_low x i (V.refl_bound _) w)
  obtain ⟨O,m,o⟩ := lists (omegaInf V)
  obtain ⟨H,n,b⟩ := lists i
  obtain ⟨S,s⟩ := V.cartesian O H
  obtain ⟨A,a⟩ := V.cartesian C S
  refine ⟨_,product_low a i k (product_low s i (IU16410.ZFCModel.trans m w) n),?_⟩
  intro p
  constructor
  · intro g
    obtain ⟨_,_,l,u,rfl⟩ := (a _).mp g
    obtain ⟨_,_,v,t,rfl⟩ := (s _).mp u
    exact form_rec ((c _).mp l) ((o _).mp v) ((b _).mp t)
  rintro ⟨e,d,l,u⟩
  rw [e]
  exact pair_of a ((c _).mpr d) (pair_of s ((o _).mpr l) ((b _).mpr u))

structure System (V : ZFCModel.{0}) where
  X : V.obj
  A : V.obj
  coords : V.Product V.omegaTwo V.omega X
  size : V.AtMost A V.omegaTwo
  records : ∀ p, V.mem p A ↔ Form V X p
  pages : Tail.Book V A

theorem setup (h : Base V T) : Nonempty (System V) := by
  obtain ⟨X,x⟩ := V.cartesian V.omegaTwo V.omega
  obtain ⟨A,b,m⟩ := forms x
  obtain ⟨D⟩ := Tail.book h b
  exact ⟨⟨X,A,x,b,m,D⟩⟩
end Glass
end
end IU1634.Native
