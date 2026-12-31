import Edge.Actual
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {F H : Real M → Prop}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

variable {J : Real M → M.obj}

/-- An elementary finite table check on a partial digit conversion. Its
input and output are fair bits. It only asks about single prefixes. -/
def PrefixBound (e : N M) (X : Real M) :=
  ∀ Y n t, n ≤ t → size (trial e X Y n t) t ≤ size (box Y n t) t

/-- A partial procedure on a label, at a fixed opposite vertex. The
output is an ordinary bit tape, from which the other endpoint is read. -/
def channel (X R B W : Real M) :=
  ∃ e Y, PrefixBound e X ∧ atom e X Y R ∧ TLe W (join B Y)

theorem weak_convert (ad : AD M) (a : Weak X R) (p : PrefixBound e X)
    (w : atom e X Y R) : Weak X Y := by
  intro D d z h
  apply a _ (through_stages e (TLe.refl _) d)
  · intro k
    apply (pull_null ad e X 0 (limR d) z k).sub
    intro V t
    obtain ⟨U,v,c⟩ := (through_iff d).mp t
    refine ⟨U,v,?_,c⟩
    intro n t l
    unfold heavy
    rw [stretch_zero]
    exact nlt (p _ _ _ l)
  exact (through_iff d).mpr ⟨Y,w,h⟩

theorem weak_atom (a : Weak X Y) (p : TLe B X) (b : TLe U X) (v : TLe U (join B Y)) :
    TLe U B := by
  obtain ⟨e,w⟩ := program_of_le v
  apply Classical.byContradiction
  intro c
  have d := raiseStages (join_le p b) (hit_stages e B U)
  exact a _ d (fun k => (atom_null e c k).sub (fun _ t => atom_iff.mpr t)) (atom_iff.mp w)

theorem actual_channel (ad : AD M) (h : Directed.High J P C) (l : TLe C B)
    (r : Directed.Root J P B R) (p : TLe B X) (a : J X = J B) (t : channel X R B W) :
    ∃ Y, Weak X Y ∧ TLe W (join B Y) := by
  obtain ⟨e,Y,b,u,v⟩ := t
  have z := actual_weak ad h (l.trans p) (R:=R) ⟨r.1,a.trans r.2⟩
  exact ⟨Y,weak_convert ad z b u,v⟩

open Directed.Design
variable {s₀ : Directed.Seed M} {d : Directed.Design M}

/-- This is the negation of Directed.Design.Common at exactly the original
ordered pair. Only the left label equality is needed. -/
theorem no_common (ad : AD M) (h : Directed.High J P C) (l : TLe C s₀.base)
    (r : Directed.Root J P s₀.base (d.root s₀)) (a : J (leftAt s₀ i) = J s₀.base)
    (q : channel (leftAt s₀ i) (d.root s₀) s₀.base (d.rightAt s₀ j)) :
    ¬∃ Z, TLe Z (leftAt s₀ i) ∧ TLe Z (d.rightAt s₀ j) ∧ ¬ TLe Z s₀.base := by
  obtain ⟨Y,m,b⟩ := actual_channel ad h l r (join_l _ _) a q
  rintro ⟨Z,u,v,w⟩
  exact w (weak_atom m (join_l _ _) u (v.trans b))

theorem actual_meet (ad : AD M) (h : Directed.High J P C) (l : TLe C s₀.base)
    (r : Directed.Root J P s₀.base (d.root s₀)) (a : J (leftAt s₀ i) = J s₀.base)
    (q : channel (leftAt s₀ i) (d.root s₀) s₀.base (d.rightAt s₀ j)) :
    Inverse.glb (leftAt s₀ i) (d.rightAt s₀ j) s₀.base :=
  ⟨join_l _ _,join_l _ _,fun Z u v => not_not.mp fun w => no_common ad h l r a q ⟨Z,u,v,w⟩⟩

end Edge
