import Directed.Triangular
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Design
variable {d : Design M} {s₀ : Seed M}

namespace Chart
variable (a₀ : Chart d s₀)

theorem left_le (s : Seed M) (i) : TLe (leftAt s i) s.tuple :=
  join_le (join_l _ _) (perm_le ((join_l _ _).trans (join_r _ _))
    ((join_r _ _).trans (join_r _ _)) _)

theorem right_le (v : d.Valid s₀) (i) : TLe (d.rightAt s₀ i) s₀.tuple :=
  join_le (join_l _ _) (perm_le ((join_l _ _).trans (join_r _ _))
    (implement_le v.2.2) _)

theorem both_left (s : Seed M) (e : i ≠ j)
    (x : TLe (leftAt s i) U) (y : TLe (leftAt s j) U) : TLe s.tuple U := by
  obtain ⟨l,r⟩ := pair_recovers e ((join_r _ _).trans x) ((join_r _ _).trans y)
  exact join_le ((join_l _ _).trans x) (join_le l r)

include a₀

theorem both_right (e : i ≠ j) (x : TLe (d.rightAt s₀ i) U) (y : TLe (d.rightAt s₀ j) U) :
    TLe s₀.tuple U := by
  obtain ⟨l,r⟩ := pair_recovers e ((join_r _ _).trans x) ((join_r _ _).trans y)
  have b := (join_l _ _).trans x
  exact join_le b (join_le l (a₀.inverse b l r))

theorem both_sides (x : TLe (leftAt s₀ i) U) (y : TLe (d.rightAt s₀ j) U) :
    TLe s₀.tuple U := by
  obtain ⟨l,r⟩ := a₀.cross x y
  exact join_le ((join_l _ _).trans x) (join_le l r)

omit a₀ in
theorem left_upper (v : d.Valid s₀) (p : TLe P s₀.base) (i : N M) :
    degree (join (leftAt s₀ i) (join P (d.root s₀))) = degree s₀.tuple := by
  have y := left_le s₀ i
  apply (degree_eq _ _).mpr
  refine ⟨join_le y (join_le (p.trans (join_l _ _))
    ((implement_le v.1).trans ((join_l _ _).trans (join_r _ _)))),?_⟩
  let U := join (leftAt s₀ i) (join P (d.root s₀))
  have r : TLe s₀.label U := (implement_le v.2.1).trans ((join_r _ _).trans (join_r _ _))
  have t : TLe (perm s₀.label s₀.chart i) U := (join_r _ _).trans (join_l _ _)
  have q := perm_le r t i
  rw [perm_cancel] at q
  exact join_le ((join_l _ _).trans (join_l _ _)) (join_le r q)

theorem right_upper (v : d.Valid s₀) (p : TLe P s₀.base) (j : N M) :
    degree (join (d.rightAt s₀ j) (join P (d.root s₀))) = degree s₀.tuple := by
  apply (degree_eq _ _).mpr
  refine ⟨join_le (right_le v j) (join_le (p.trans (join_l _ _))
    ((implement_le v.1).trans ((join_l _ _).trans (join_r _ _)))),?_⟩
  let U := join (d.rightAt s₀ j) (join P (d.root s₀))
  have b : TLe s₀.base U := (join_l _ _).trans (join_l _ _)
  have r : TLe s₀.label U := (implement_le v.2.1).trans ((join_r _ _).trans (join_r _ _))
  have t : TLe (perm s₀.label (d.right s₀) j) U := (join_r _ _).trans (join_l _ _)
  have q := perm_le r t j
  rw [perm_cancel] at q
  exact join_le b (join_le r (a₀.inverse b r q))

theorem edge (h : High J P C) (v : d.Valid s₀) (p : TLe C s₀.base)
    (u : J (leftAt s₀ i) = degree (join P (d.root s₀)))
    (w : J (d.rightAt s₀ j) = degree (join P (d.root s₀))) :
    Edge J C (join P (d.root s₀)) (leftAt s₀ i) (d.rightAt s₀ j) := by
  let X := leftAt s₀ i
  let W := d.rightAt s₀ j
  have g : degree (join X W) = degree s₀.tuple :=
    (degree_eq _ _).mpr ⟨join_le (left_le _ _) (right_le v _),
      a₀.both_sides (join_l _ _) (join_r _ _)⟩
  have l : TLe C X := p.trans (join_l _ _)
  refine ⟨⟨l,u,(left_upper v (h.1.trans p) i).trans g.symm⟩,
    ⟨p.trans (join_l _ _),w,(a₀.right_upper v (h.1.trans p) j).trans g.symm⟩,?_⟩
  intro z
  exact h.omits l u ((implement_le v.1).trans
    (a₀.cross (TLe.refl X) ((degree_eq _ _).mp z).2).1)
end Chart
end Design
end Directed
