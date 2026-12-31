import MartinLR.Passage.Catalog
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {C e l : N M} {L : Real M → Table M}

variable {F : Real M → M.obj} {Z f r : Real M} {J : Catalog X}

/-- The lower program on a positive piece is independent of the prices.
No table tests or selection of a single tape enter this definition. -/
def lowerPiece (B X f : Real M) (e : N M) :=
  ∀ r, ¬OpenAt B 0 r → ∃ Y, IU8114.Finite.Implements (join f r) e (Cyl Y) ∧
    MartinLof (jump (join X r)) Y

def indexB (J : Catalog X) (Z f : Real M) (e : N M) :=
  exponent (clopen J Z) (reader f e)

structure InputWitness (F : Real M → M.obj) (B X f Z : Real M)
    (J : Catalog X) (e : N M) (r Y : Real M) : Prop where
  selected : Selected F B X f Z (reader f e) (clopen J Z) r
  above : TLe (join X r) (join f r)
  random : MartinLof (jump (join X r)) Y
  below : TLe Y (join f r)
  clock : Computes (bit (join f r)) (firstTime (join f r) e)
  actual : ∀ n, Machine.Smallest (returnsBy (join f r) e n) (firstTime (join f r) e n) ∧
    firstWord (join f r) e n = Cyl Y n
  atTime : ∀ n, n ≤ firstTime (join f r) e n ∧ indexB J Z f e n r ≤ n ∧
    clopen J Z n (indexB J Z f e n r) (Cyl Y n) (firstTime (join f r) e n) r ∧
    finalB (clopen J Z) (reader f e) n r = stretch (pow (indexB J Z f e n r)) (ev n)
  minimal : ∀ n i, i < indexB J Z f e n r →
    ¬clopen J Z n i (Cyl Y n) (firstTime (join f r) e n) r

theorem on_selected (g : TLe X f) (a : lowerPiece B X f e)
    (s : Selected F B X f Z (reader f e) (clopen J Z) r) :
    ∃ Y, InputWitness F B X f Z J e r Y := by
  obtain ⟨Y,u,b⟩ := a r s.onPiece
  have v (n : N M) : (reader f e).done n r := success u n
  have z (n : N M) : (reader f e).word n r = Cyl Y n := firstWord_eq u n
  refine ⟨Y,s,join_le (g.trans (join_l f r)) (join_r f r),b,readTLe u,timePC u,
    fun n => ⟨time_spec (success u n),firstWord_eq u n⟩,?_,?_⟩
  · intro n
    obtain ⟨k,t⟩ := s.cut n (v n)
    rw [z n] at t
    exact ⟨(time_spec (success u n)).1.1,k,t,ite_eq_left (v n)⟩
  intro n i h p
  apply ((clopenTables J Z).firstCut (v n)).2 _ h
  refine ⟨ll (.inr h) (s.cut n (v n)).1,?_⟩
  rw [z n]
  exact p

/-- Obtain the scheduling data with parameter X for all weight systems
and the possibly stronger oracle f for the clock and stream. -/
theorem clopen_tape (ad : AD M) (dc : DC M) (d : DegreeMap F) (u : OnCone (Raises F)) :
    ∃ b, ∀ X, TLe b X → ∀ (B f Z : Real M) (J : Catalog X) (e C l : N M),
      F X = degree f → MartinLof X Z → lowerPiece B X f e →
      Presentation B X (reader f e) (clopen J Z) C →
      ¬Thin (fun r => ¬OpenAt B 0 r) l →
      ∃ r Y, InputWitness F B X f Z J e r Y := by
  obtain ⟨a,v⟩ := final_tape ad dc d u
  obtain ⟨b,h⟩ := u
  refine ⟨join a b,?_⟩
  intro X x B f Z J e C l g z k t p
  obtain ⟨y,m,q,_⟩ := h X ((join_r a b).trans x)
  have w := q.trans (((degree_eq y f).mp (m.symm.trans g)).1)
  obtain ⟨r,s⟩ := v X ((join_l a b).trans x) B f Z _ _ C l g z (clopenTables J Z) t p
  exact ⟨r,on_selected w k s⟩

end MartinLR.Weighted
