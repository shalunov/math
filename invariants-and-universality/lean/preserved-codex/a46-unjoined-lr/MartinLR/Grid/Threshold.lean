import MartinLR.Grid.Raw
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 310000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

namespace Journal
variable (J : Journal C (join w X) e)

variable {D A₀ T : Real M} {clock b' Q : Fn M} {H' : Catalogue w}

theorem empty (u : TLe (join w X) Y) (a : TLe A₀ Y) (y : C.o = IU823FO.bit Y)
    (H : Catalogue w) (T : Real M) (k v : N M) :
    ¬(J.observer H u a y).clopen.hit ((J.board k).idAt (J.last k)) v T := by
  let O := J.observer H u a y
  let i := (J.board k).idAt (J.last k)
  rintro ⟨j,t,_⟩
  obtain ⟨r,_,_,p,b,m,_⟩ := ((O.lists (O.address i T)).has (i:=j) t).2
  have eq : lo (O.address i T) = i := lo_cp _ _
  rw [eq] at b m
  have s : O.stop i = 0 := J.terminal_blank k
  have n : O.n i = (J.board k).len (J.last k) := (J.header_values u a y H (refl _)).1
  rw [s] at b
  rw [n] at m
  exact lt0 _ (tll (J.len_pos _ _) (ll m (ltS.mp b)))

def FailsAt (K D T : Real M) (O : Observations Y) (k) :=
  ∀ n, 0 < n → ∀ c : Coins n,
    n*J.massRoot k < pow (J.board k).exp * score c (Cut.mask K 0)
      (weighted (J.last k) (J.amount k) (O.values (J.board k).idAt D)) T

def SucceedsAt (K D : Real M) (O : Observations Y) (i) :=
  ∀ T, pow (O.r i)*score (O.clopen.cube i) (Cut.mask K (S 0))
    (fun x => bit (O.clopen.hit i (Cyl D (O.n i)) x)) T ≤ pow (O.width i)

def Scheduled (K D T : Real M) (O : Observations Y) :=
  ∃ b, (∀ k, b ≤ S k → J.FailsAt K D T O k ∧
    ∀ i, i ≤ J.last k → SucceedsAt K D O ((J.board k).idAt i)) ∧
    ∀ i, b ≤ S i → SucceedsAt K D O (S i)

theorem root_leaf (K D T : Real M) (O : Observations Y) (b : N M)
    (l : ∀ k, b ≤ S k → J.FailsAt K D T O k ∧ SucceedsAt K D O (S k)) :
    J.Scheduled K D T O := by
  refine ⟨b,fun k t => ⟨(l k t).1,fun i r => ?_⟩,fun i z => (l i z).2⟩
  have g := ll (J.increments k) (J.known r).2.2.2.2.1
  rcases casesN ((J.board k).idAt i) with e|⟨p,e⟩
  · rw [e] at g
    exact False.elim (lt0 _ (Sle.mp g))
  rw [e] at g ⊢
  exact (l p (ll t g)).2
end Journal
end Schedule.Replay
end MartinLR.Grid
