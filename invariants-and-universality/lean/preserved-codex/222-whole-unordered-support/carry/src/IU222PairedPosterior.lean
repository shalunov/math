import IU222UpdateLaw
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y Z W : Real M → Real M}

def LearnsIndex (P : Real M → Prop) (X Y Z : Real M → Real M) (r : Real M) :=
  P r → ∀ b d, 0 < d → ∀ i a t, 0 < a → a < t → ∃ m, ∀ j, m ≤ j →
    (Reading P X Y (Indexed Y Z) i (Cyl (X r) (baseAt b d j)) r a t ↔ readIndex Y Z r = i)

theorem learns_index (ad : AD M) (h : ChangeData P X Y Z) :
    AE M (LearnsIndex P X Y Z) := by
  apply (learns_ae ad h.domain h.input h.left h.recover (indexTests h)).imp
  intro r g z b d v i a t l m
  obtain ⟨k,u⟩ := g z i a t l m
  exact ⟨k,fun j w => u _ (ll w (base_cover v b j))⟩

def SideLaw (P : Real M → Prop) (X Y Z W : Real M → Real M) (r : Real M) :=
  Settles P X Y (digitTest X) r ∧ Settles P X Y (Indexed Y Z) r ∧
    Settles P X Y (BothTests (Indexed Y Z) (digitTest X)) r ∧
    LearnsIndex P X Y Z r ∧ Updates P X Y Z W r

theorem side_law (ad : AD M) (h : ChangeData P X Y Z)
    (g : SignalD M W) (k : JointView P Y Z W) : AE M (SideLaw P X Y Z W) :=
  (settles_ae ad h.domain h.input h.left (digitTests h.input)).both
    ((settles_ae ad h.domain h.input h.left (indexTests h)).both
      ((settles_ae ad h.domain h.input h.left (bothTestsD (indexTests h) (digitTests h.input))).both
        ((learns_index ad h).both (updates_ae ad h g k))))

/-- The very same refined digit readout is used on both sides. The
index is the least certified recoding in the corresponding direction. -/
def PairedLaw (P : Real M → Prop) (X Y Z : Real M → Real M) (r : Real M) :=
  Settles P X (Together Y Z) (digitTest X) r ∧
    SideLaw P X Y Z (Together Y Z) r ∧ SideLaw P X Z Y (Together Y Z) r

theorem paired_law (ad : AD M) (h : ChangeData P X Y Z) : AE M (PairedLaw P X Y Z) := by
  have g : SignalD M (Together Y Z) := fun r => (h.left r).join (h.right r)
  exact (settles_ae ad h.domain h.input g (digitTests h.input)).both
    ((side_law ad h g (joint_view P Y Z)).both
      (side_law ad h.swap g (joint_view P Y Z).symm))

def CodedReadings (P : Real M → Prop) (X Y : Real M → Real M)
    (T : N M → Real M → Prop) :=
  ∃ H, ∃ B : Real M, Borel H B ∧
    ∀ r i w a b, bit (value H (Y r)) (forecastKey i w a b) = 1 ↔ Reading P X Y T i w r a b

theorem coded_readings (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    {T : N M → Real M → Prop} (t : ChoiceDef M T) : CodedReadings P X Y T := by
  obtain ⟨H,B,s,_,q⟩ := lower_bank p x y t
  exact ⟨H,B,s,fun r => q (Y r)⟩

end IU222FO.Decode
