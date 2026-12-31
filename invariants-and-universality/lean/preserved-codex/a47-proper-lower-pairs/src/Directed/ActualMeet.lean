import Directed.Opposite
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


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

open LeastPredecessor.Internal

open _root_.Edge FirstJump.Minima.Internal

theorem avoid_opposite (ad : AD M) (f : Programs g D₀)
    (a : Inside x₀) (l : Range g x₀) (h : AE (fun Z => Encoding g D₀ Z (expand g Z)))
    (b : TLe B X) (u : TLe U X) (v : ¬TLe U B) (i j e : N M) :
    AE (fun R => ¬opposite D₀ B (name g.project x₀) U i j e R) := by
  have y := (label_ns ad a l h B i j).1.glb ad b
  apply (h.both y).mono
  rintro R ⟨p,t⟩ w
  exact v (t.2.2 U u (implement_le (opposite_read f a l p w)))

theorem converted (f : Programs g D₀) (a : Encoding g D₀ R r₀) (b : Encoding g D₀ Z x₀) (B : Real M) :
    _root_.Edge.converted D₀ B R Z := by
  obtain ⟨u,l,p,t⟩ := a
  obtain ⟨v,m,q,_⟩ := b
  have w : D₀.seed B R Z = seedOf g B r₀ x₀ := by
    unfold Design.seed
    rw [Program.readout_exact p,Program.readout_exact q]; rfl
  have y := f.mult B _ _ u v l m
  have z : D₀.right (seedOf g B r₀ x₀) = output g B r₀ x₀ := Program.readout_exact y
  unfold _root_.Edge.converted
  dsimp only
  rw [w,z]
  exact ⟨p,q,y,Program.readout_exact t⟩

theorem at_root (c : _root_.Edge.converted D₀ B R Z)
    (w : TLe U (D₀.rightAt (D₀.seed B R Z) j)) (i : N M) :
    ∃ e, opposite D₀ B (perm (D₀.seed B R Z).label (D₀.seed B R Z).chart i) U i j e R := by
  obtain ⟨e,q⟩ := program_of_le w
  refine ⟨e,_,c.1,_,?_,q⟩
  rw [perm_cancel]
  exact c.2.2.1

/-- Meet at an actual (possibly non-generic over B) root. Draws are used
only to bound a test on independently resampled labels. The actual test
is composed with two program runs before applying weak 2-randomness. -/
theorem actual_meet (ad : AD M) (d : High J P C) (p : TLe C B) (q : Root J P B R)
    (f : Programs g D₀) (h : AE (fun Z => Encoding g D₀ Z (expand g Z)))
    (a : Encoding g D₀ R r₀) (b : Encoding g D₀ Z x₀) (i j : N M)
    (y : J (Design.leftAt (D₀.seed B R Z) i) = J B) :
    Inverse.glb (Design.leftAt (D₀.seed B R Z) i) (D₀.rightAt (D₀.seed B R Z) j) B := by
  let s := D₀.seed B R Z
  let X := Design.leftAt s i
  let x := turn g r₀ i x₀
  have l : TLe B X := join_l _ _
  have u := actual_weak ad d (p.trans l) (R:=R) ⟨q.1,y.trans q.2⟩
  have z : perm s.label s.chart i = name g.project x := by
    simp only [s,Design.seed,Program.readout_exact a.2.2.1,Program.readout_exact b.2.2.1,
      x,turn_name a.1 b.1]
  have t : TLe (name g.project x) X := by rw [←z];exact join_r _ _
  have m : Range g x := (left_transport a.1 g i).in_range b.1 b.2.1
  refine ⟨l,join_l _ _,?_⟩
  intro U hX hW
  apply Classical.byContradiction
  intro e
  obtain ⟨k,r⟩ := at_root (converted f a b B) hW i
  rw [show perm (D₀.seed B R Z).label (D₀.seed B R Z).chart i = _ from z] at r
  exact weak_avoid u (opposite_presented l t hX D₀ i j k)
    (avoid_opposite ad f (turn_inside a.1 b.1 g i) m h l hX e i j k) r

end Product

end Directed
