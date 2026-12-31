import Inverse.Split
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

variable {F : Real M → Real M → Prop}

theorem coneD (d : BiRegion M F) : Region M (fun x => OnCone (F x)) := by
  intro Γ A x a
  apply D.exR
  exact upperSetD d a.up (RV.view (V.last _))

/-- The exceptional alternative is itself a cone. -/
theorem negativeCone (ad : AD M) (d : BiRegion M F) (v : degreeClosed F)
    (r : Real M) (p : ¬ OnCone (F r)) : OnCone (fun y => ¬F r y) := by
  apply cone_of_cofinal ad _ (fun x => (d (RV.const r) x).neg)
    (fun x y e n g => n (v r _ _ e.symm g))
  intro b
  apply Classical.byContradiction
  intro h
  exact p ⟨b,fun y l => Classical.byContradiction fun q => h ⟨y,l,q⟩⟩

/-- A uniform bound from arbitrarily high witnesses for each fixed
threshold. The exceptional input set may initially vary with that
threshold. There is no choice of representatives on all degrees. -/
theorem uniformUpper (ad : AD M) (d : BiRegion M F) (v : degreeClosed F)
    (a : ∀ b, AE (fun r => ∃ y, TLe (join b r) y ∧ F r y)) :
    ∃ c, AE (fun r => upperSet F r (join c r)) := by
  let H := fun r y => ¬OnCone (F r) → ¬F r y
  have p : BiRegion M H := fun r y => (coneD d r).neg.imp (d r y).neg
  have g (r) : OnCone (H r) := by
    by_cases e : OnCone (F r)
    · exact ⟨r,fun _ _ s => (s e).elim⟩
    obtain ⟨b,k⟩ := negativeCone ad d v r e
    exact ⟨b,fun y l _ => k y l⟩
  obtain ⟨c,h⟩ := fairBound (F:=H) ad p
    (fun k => empty_price (fun x n => n (g x)) k)
  apply fairBound ad d
  apply (h.both (a c)).mono
  rintro r ⟨q,y,t,z⟩
  exact Classical.byContradiction fun n => q y t n z

/-- If a subrelation is cofinal in each full section, the same single
cutoff can be obtained after discarding one null set of inputs. -/
theorem cofinalUpper (ad : AD M) (d : BiRegion M F) (v : degreeClosed F)
    (a : AE (fun r => ∀ b, ∃ y, TLe b y ∧ F r y)) :
    ∃ c, AE (fun r => upperSet F r (join c r)) :=
  fairBound ad d (a.mono fun r h =>
    cone_of_cofinal ad _ (fun y => d (RV.const r) y) (v r) h)

end Inverse
