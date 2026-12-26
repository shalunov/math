import L821Conull

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z} {z : ZFModel M}

variable {X Y W : Type} [GameData M X] [GameData M Y] [GameData M W]
open InvariantsUniversality.Chapter8.ClassHitTests
open scoped ENNReal

def pieceOpens (f : ℕ → Piece M) := fun m : ℕ => yesSet (f m.unpair.2) m.unpair.1

theorem coded_piece_opens {f : ℕ → Piece M} (h : IFun z f) :
    openSequence M (pieceOpens f) := by
  let i := (IFun.fst z ℕ Word).split
  let w := IFun.snd z ℕ Word
  exact IPred.toOpen (B:=fun n v => (f n.unpair.2).2.val (n.unpair.1,v))
    ((h.app2.comp i.app2).mark (i.app1.zip w))

theorem coded_omissions {f : ℕ → Piece M} (h : IFun z f) :
    openSequence M (fun n => omitSet (f n)) :=
  IPred.toOpen (B:=fun n => (f n).1.val)
    ((h.app1.up Word).mark (IFun.snd z ℕ Word))

/-- Measure half of §8.2.1, for transitive membership models.
The domain certificate is one internal sequence of open sets. -/
theorem printed_local_selection_measure_821 (M : Z) (zf : ZFModel M) (ad : AD M)
    (R : Z) (hR : R ∈ M) (_typed : Typed M R) (total : Total M R) :
    ∃ f : Tape → Tape, codedSelector M f ∧
      ∃ E : ℕ → Set Tape, openSequence M E ∧
        (∀ n, fairHaar (E n) ≤ (2⁻¹ : ℝ≥0∞)^n) ∧
        ∀ x, realIn M x → x ∉ ⋂ n, E n → holds R x (f x) := by
  obtain ⟨f,h,v⟩ := best_pieces zf ad hR
  have zero := full_cover zf ad hR total h v
  obtain ⟨E,a,b,c⟩ := small_cover h.app1 zero
  let U := pieceOpens f
  let D := fun n => omitSet (f n)
  refine ⟨pasteBits U D,paste_coded zf (coded_piece_opens h) (coded_omissions h),
    E,a,b,fun x hx out => ?_⟩
  obtain ⟨j,l⟩ := firstPiece_exists (E:=D) (x:=x) (fun e => out (c e))
  obtain ⟨y,r,q⟩ := (v j).1 ⟨x,hx⟩ l.1
  have e : pasteBits U D x = y.val := by
    apply paste_eval l
    intro n
    simpa [U,pieceOpens] using q n
  rw [e]
  exact r

#print axioms printed_local_selection_measure_821
#check @printed_local_selection_measure_821

end IU821Internal

