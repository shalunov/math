import MartinLR.Recovery.Assured
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
variable {I J K : Γ → N M} {C : Γ → Real M}

open FirstJump.Coding.Internal (Later finite_later Binary)
variable {o R R' u' r' s' y' : Real M} {e g m : N M} {R₀ T Y : Γ → Real M}

def Settled (z : Real M) (k m : N M) (R : Real M) :=
  ∃ w, Common z k m (evenPart R) w

theorem settledD (z : Real M) (k : N M) : ChoiceDef M (Settled z k) := by
  intro Γ A I C m R
  apply D.exN
  exact commonD _ _ m.up (evenD R.up) (Num.norm (V.last A))

theorem settledL (z : Real M) (k m : N M) : Local (ev (ev m)) (Settled z k m) := by
  rintro _ _ a ⟨w,v⟩
  exact ⟨w,(common_local _ _ _ (split_agree a).1) ▸ v⟩

theorem settled_nest (z : Real M) (k : N M) : nested (Settled z k) :=
  fun l _ ⟨w,v⟩ => ⟨w,common_grows v l⟩

theorem settled_table (p : Settled z k m R) (q : Moves R y z) :
    table (ev m) (selectorCode z k m) (evenPart R) = some (Cyl y k) := by
  rw [read_selector]
  have x := response_spec z k m (evenPart R)
  cases l : accept (response z k m (evenPart R)) with
  | none => exact (x.2 l p).elim
  | some w => exact congrArg some (x.1 w l y (q m)).symm

theorem selector_correct (z : Real M) (k m : N M) :
    Correct z k (table (ev m) (selectorCode z k m)) := by
  intro c y u w e
  rw [read_selector] at e
  exact ((response_spec z k m c).1 w e y (u m)).symm

def Observed (o : Real M) (e g n w k m l : N M) (R : Real M) :=
  ∃ v, table m l (evenPart R) = some v ∧
    NearFull (fun s => ∀ y, InCyl y v → Signal o e g n k R s y) w

theorem observed (p : Assured o z e g n w k R) (a : Settled z k m R) :
    Observed o e g n w k (ev m) (selectorCode z k m) R := by
  obtain ⟨y,t⟩ := move_total (evenPart (evenPart R)) (oddPart (evenPart R)) z
  refine ⟨Cyl y k,settled_table a t,near_mono (p R y (fun _ _ => rfl) t) ?_⟩
  exact fun _ u _ h => signal_extends u (refl _) (fun _ _ => rfl)
    (fun _ _ => rfl) (agreeCyl h)

end Triangle
end MartinLR.Recovery
