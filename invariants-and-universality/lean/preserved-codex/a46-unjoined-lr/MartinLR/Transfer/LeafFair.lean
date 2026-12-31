import MartinLR.Transfer.FromScheduler
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

theorem amplify {E : Real M → Prop} {b : Coins m} {r n : N M}
    (g : Region M E) (l : Local b.width E) (w : b.width≤n)
    (q : pow r*Energy.mass b (ind E)≤pow b.width)
    (z : Coins (pow n)) (v : z.width=n) :
    pow r*Energy.mass z (ind E)≤pow n := by
  rw [ind_mass b g l] at q
  have f : Local z.width E := fun x y a => l _ _ (a.mono (by rwa [v]))
  rw [ind_mass z g f,v]
  obtain ⟨a,rfl⟩ := apart w
  rw [size_scale g l,SignStream.scale,plus_eq,powPlus]
  rw [show pow r*(IU821FO.size E b.width * pow a) = pow r*IU821FO.size E b.width * pow a by grind]
  exact mul_rle q _

theorem leaf_fair (l : i<J.last k) (s : Journal.SucceedsAt C.K D O ((J.board k).idAt i))
    (T : Real M) :
    pow (O.r ((J.board k).idAt i)) * Schedule.score (coins J O k) (Cut.mask C.K (S 0))
      (O.values (J.board k).idAt D i) T ≤ pow (span J O.width k) := by
  let d := (J.board k).idAt i
  let E := fun y => O.clopen.hit d (Cyl D (O.n d)) (fill (Cut.mask C.K (S 0)) T y)
  have p : LocalPred M (Cut.mask C.K (S 0)) := Cut.maskD C.K (S 0)
  have g : Region M E := fun y =>
    O.clopen.hitD _ (Num.const _) (fillD p (RV.const T) y)
  have v : Local (O.width d) E := by
    intro x y a
    have t : Agree (fill (Cut.mask C.K (S 0)) T x) (fill (Cut.mask C.K (S 0)) T y)
        (O.clopen.width d) := by
      intro j h
      rw [fill_bit p,fill_bit p,a _ h]
    simp [E,Clopen.hit,Clopen.raw,cyl_eq t]
  exact amplify (b:=O.clopen.cube d) g v (small J O.wPC.1 l) (s T) (coins J O k) rfl

end Visits
end MartinLR.Transfer
