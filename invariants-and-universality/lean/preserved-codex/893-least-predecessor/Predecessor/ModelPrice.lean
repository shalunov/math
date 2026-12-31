import Predecessor.ModelObstruction
import LeastPredecessor.Internal.Bridge

/-! Identify the two conventions for the strict nine-tenths comparison
and restrict a localized section to the sample cylinder. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal.Shifted (AE NearFull dense_cylinder random_ae)
open FirstJump.Prescribed.Internal (OneGeneric)
noncomputable section
namespace LeastPred.Internal
open Classical Computes
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A G R Z X Y : Real M} {i j k e w : N M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

open RR.Internal.Reading RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Internal.Shifted (hundred two)
open FirstJump.Internal.Estimates (compact_union)
variable {P T : Real M → Prop} {m n a b t : N M}

open LeastPredecessor.Internal (enough pieces request piecesD piecesR piecesL samples_eventually
  requestD sample_count search_success cover cover_code cover_carries upperAt upper_avoid)
variable {l : N M}

theorem scale_nine (a : N M) : times (nine M) a = LeastPredecessor.Internal.nine a := by
  rw [nine,timesS,power_left]
  change plus (stretch a (S (S (S 0)))) a = _
  simp only [stretch_s,stretch_zero,LeastPredecessor.Internal.nine,ev]

theorem scale_ten (a : N M) : times (S (nine M)) a = LeastPredecessor.Internal.ten a := by
  rw [timesS,scale_nine]
  rfl

theorem mass_inside (w : N M) (v : ∀ r, T r → InCyl r w) (n : N M) :
    amt T (sample w) (lo w) n = size T n := by
  have a : onBlock T (sample w) (lo w) = T := by
    funext x
    exact propext ⟨fun h => h.2,fun h => ⟨(sample_mem w).same (v _ h),h⟩⟩
  rw [amt,a]

theorem count_iff (t : N M) (v : ∀ r, T r → InCyl r w) :
    Fraction w (plus t (lo w)) T ↔ LeastPredecessor.Internal.nine (pow t) <
      LeastPredecessor.Internal.ten (size T (plus t (lo w))) := by
  have a : onBlock universeSet (sample w) (lo w) = fun r => InCyl r w := by
    funext x
    exact propext ⟨fun h => (sample_mem w).transfer h.1,fun h => ⟨(sample_mem w).same h,trivial⟩⟩
  rw [Fraction,scale_nine,scale_ten,mass_inside w v,amt,a,sample_count]

theorem within_sample (p : NearFull P w) : NearFull (fun x => P x ∧ InCyl x w) w := by
  obtain ⟨U,k,h,g⟩ := p
  exact ⟨U,k,fun x r a => ⟨h x r a,(sample_mem w).transfer r⟩,g⟩

theorem fix_stage (ad : AD M) {F : N M → Real M → Prop}
    (d : Region M P) (p : NearFull P w) (f : ChoiceDef M F)
    (e : ∀ x, P x → ∃ i, ∀ j, i ≤ j → F j x) :
    ∃ i, NearFull (F i) w := by
  obtain ⟨i,U,k,b,l⟩ := uniform_tail ad d p f e
  exact ⟨i,U,k,fun x s t => (b x s t).2 i (refl _),l⟩

end LeastPred.Internal
