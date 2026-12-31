import Inverse.Roots
import FirstJump.Internal.Shifted.Random
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

/-- A one-word test at every precision. -/
theorem random_not_le (z : MartinLof X Z) : ¬ TLe Z X := by
  intro p
  let g := fun i => cp 1 (Cyl Z (S (S (lo i))))
  have q : Computes (bit X) g :=
    (kon 1).pair (Computes.tab (r:=fun _ => bit Z) ident.left.succ.succ
      (Computes.ap p ident.right))
  obtain ⟨U,h⟩ := represents q.1
  have d (j w) : Mark U j w ↔ w = Cyl Z (S (S j)) := by
    rw [h]
    simp only [g,lo_cp]
    exact ⟨fun ⟨_,e⟩ => (cp_inj e).2.symm,fun e => ⟨0,by rw [e]⟩⟩
  have a : Sparse U := by
    constructor
    · intro j w t
      rw [(d _ _).mp t,Cyl,lo_tab]
      exact next _
    exact fun j w v a b _ => ((d _ _).mp a).trans ((d _ _).mp b).symm
  obtain ⟨j,u⟩ := z _ _ q h a.budget
  exact u ⟨_,(d _ _).mpr rfl,own _ _⟩

/-- Name-level form of Base, as in the published base_iff. -/
def Base (C H Y : Real M) :=
  TLe C Y ∧ ∃ Z, MartinLof Y Z ∧ degree (join Y Z) = degree H

def Least (C H Y : Real M) :=
  Base C H Y ∧ ∀ V, Base C H V → TLe Y V

def Pair (C B Y Z : Real M) :=
  Least C (join C B) Y ∧ Least B (join C B) Z

theorem Base.strict (h : Base C T Y) : ¬ TLe T Y := by
  obtain ⟨_,Z,u,p⟩ := h
  exact fun q => random_not_le u (((join_r _ _).trans ((degree_eq _ _).mp p).1).trans q)

theorem Base.below (h : Base C T Y) : TLe Y T := by
  obtain ⟨_,_,_,p⟩ := h
  exact (join_l _ _).trans ((degree_eq _ _).mp p).1

theorem Base.chg (h : Base C T Y) (c : TLe B C) (t : degree T = degree X)
    (y : degree Y = degree Z) : Base B X Z := by
  obtain ⟨p,u,r,g⟩ := h
  obtain ⟨a,b⟩ := (degree_eq _ _).mp y
  exact ⟨c.trans (p.trans a),u,random_down b r,
    (join_eq_degree y.symm (rfl : degree u = _)).trans (g.trans t)⟩

theorem Least.chg (h : Least C T Y) (c : degree C = degree B)
    (t : degree T = degree X) (y : degree Y = degree Z) : Least B X Z := by
  obtain ⟨a,b⟩ := (degree_eq _ _).mp c
  exact ⟨h.1.chg b t y,fun v g => ((degree_eq _ _).mp y).2.trans
    (h.2 v (g.chg a t.symm rfl))⟩

theorem Pair.unique (h : Pair C B X Y) (g : Pair C B U V) :
    degree X = degree U ∧ degree Y = degree V :=
  ⟨(degree_eq _ _).mpr ⟨h.1.2 _ g.1.1,g.1.2 _ h.1.1⟩,
   (degree_eq _ _).mpr ⟨h.2.2 _ g.2.1,g.2.2 _ h.2.1⟩⟩

theorem Pair.chg (h : Pair C B X Y) (a : degree C = degree U)
    (b : degree B = degree V) (x : degree X = degree W) (y : degree Y = degree Z) :
    Pair U V W Z :=
  ⟨h.1.chg a (join_eq_degree a b) x,h.2.chg b (join_eq_degree a b) y⟩

theorem undefined_comparable (e : TLe B C) : ¬ ∃ X Y, Pair C B X Y := by
  rintro ⟨X,Y,h⟩
  exact h.1.1.strict ((join_le (TLe.refl _) e).trans h.1.1.1)

theorem rootBase {J : Real M → M.obj} (p : TLe P Y)
    (r : ∃ Z, MartinLof (jump Y) Z ∧ J Y = degree (join P Z))
    (g : inFiber J B X T Y) (c : TLe C Y) : Base C T Y := by
  obtain ⟨Z,z,e⟩ := r
  refine ⟨c,Z,random_down (le_jump _) z,?_⟩
  have a : degree (join Y Z) = degree (join Y (join P Z)) :=
    (degree_eq _ _).mpr ⟨join_le (join_l _ _) ((join_r _ _).trans (join_r _ _)),
      join_le (join_l _ _) (join_le (p.trans (join_l _ _)) (join_r _ _))⟩
  exact a.trans ((join_eq_degree (rfl : degree Y = _) (e.symm.trans g.2.1)).trans g.2.2)

end Inverse
