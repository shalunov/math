import Directed.Vertices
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

/-- The remaining spectral obstruction records actual witness programs
and their non-null joint success event at the unselected row. -/
def Inactive (d : Design M) (P : Real M) (s : Seed M) (i j : N M) :=
  ∃ n b, (b = 0 ∨ b = 1) ∧ ask s n ≠ b ∧
    ∃ h, TLe h (join P (d.root s)) ∧ Sample P (d.sampler (cp n b)) h ∧
    ∃ a c, ¬AE (fun E => ¬Trial (Difference (d.prime (cp n b)) h)
      (leftAt s i) (d.rightAt s j) a c E)

def Common (d : Design M) (s : Seed M) (i j : N M) :=
  ∃ Z, TLe Z (leftAt s i) ∧ TLe Z (d.rightAt s j) ∧ ¬TLe Z s.base

theorem test_or_inactive (ad : AD M) (h : MartinLof P (d.root s₀)) (a : d.Active s₀)
    (i j : N M) : Tagged d P (join P (d.root s₀)) (leftAt s₀ i) (d.rightAt s₀ j) s₀ ∨
    d.Inactive P s₀ i j := by
  apply or_iff_not_imp_right.mpr
  intro g n b u
  constructor
  · intro t
    apply Classical.byContradiction
    intro e
    exact g ⟨n,b,u,e,(spec_programs ad).mp t⟩
  intro v
  rw [←v]
  exact active_test h a i j n

def Coherent (d : Design M) (J : Real M → M.obj) (P : Real M) (s : Seed M) :=
  Root J P s.base (d.root s) ∧
  (∀ i, J (leftAt s i) = J s.base) ∧ (∀ j, J (d.rightAt s j) = J s.base)

theorem Chart.decide (a₀ : d.Chart s₀) (ad : AD M) (h : High J P C)
    (v : d.Valid s₀) (p : TLe C s₀.base) (a : d.Active s₀) (w : d.Coherent J P s₀)
    (i j : N M) : d.Inactive P s₀ i j ∨ d.Common s₀ i j ∨
    d.decode J P C (leftAt s₀ i) (d.rightAt s₀ j) = some (d.report s₀ i j) := by
  obtain ⟨⟨r,t⟩,l,u⟩ := w
  rcases test_or_inactive ad r a i j with z|g
  · right
    apply or_iff_not_imp_left.mpr
    intro m
    have e := a₀.edge h v p ((l i).trans t) ((u j).trans t)
    apply Original.read h
    exact ⟨v,r,p,t,e,⟨join_l _ _,join_l _ _,
      fun Z b c => not_not.mp fun f => m ⟨Z,b,c,f⟩⟩,z⟩
  exact .inl g

theorem Chart.separate (a₀ : d.Chart s₀) (h : High J P C) (v : d.Valid s₀)
    (p : TLe C s₀.base) (w : d.Coherent J P s₀) :
    (∀ i j, Edge J C (join P (d.root s₀)) (leftAt s₀ i) (d.rightAt s₀ j)) ∧
    (∀ i j, i ≠ j →
      degree (leftAt s₀ i) ≠ degree (leftAt s₀ j) ∧
      degree (join (leftAt s₀ i) (leftAt s₀ j)) = degree s₀.tuple) ∧
    ∀ i j, i ≠ j →
      degree (d.rightAt s₀ i) ≠ degree (d.rightAt s₀ j) ∧
      degree (join (d.rightAt s₀ i) (d.rightAt s₀ j)) = degree s₀.tuple := by
  obtain ⟨⟨_,t⟩,l,u⟩ := w
  refine ⟨fun i j => a₀.edge h v p ((l i).trans t) ((u j).trans t),?_,?_⟩
  · intro i j e
    refine ⟨?_,(degree_eq _ _).mpr ⟨join_le (left_le _ _) (left_le _ _),
      both_left _ e (join_l _ _) (join_r _ _)⟩⟩
    intro f
    have b := both_left _ e (TLe.refl _) ((degree_eq _ _).mp f).2
    exact h.omits (p.trans (join_l _ _)) ((l i).trans t)
      ((implement_le v.1).trans (((join_l _ _).trans (join_r _ _)).trans b))
  intro i j e
  refine ⟨?_,(degree_eq _ _).mpr ⟨join_le (right_le v _) (right_le v _),
    a₀.both_right e (join_l _ _) (join_r _ _)⟩⟩
  intro f
  have b := a₀.both_right e (TLe.refl _) ((degree_eq _ _).mp f).2
  exact h.omits (p.trans (join_l _ _)) ((u i).trans t)
    ((implement_le v.1).trans (((join_l _ _).trans (join_r _ _)).trans b))

end Design
end Directed
