import IU222StoppedPenalty
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


def strain (P : Real M → Prop) (X Y : Real M → Real M) (o d a z : N M)
    (B : N M → Real M → N M) (j : N M) (r : Real M) :=
  square (gap (digitScore P X Y o d z j a r) (B j r))

theorem strainD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d a z : N M) (u : Indices M B) : Indices M (strain P X Y o d a z B) := by
  intro Γ A i r h l
  have v := gapD (scoreD p x y o d (Num.const z) h (Num.const a) l) (u h l)
  exact weightedD v v

theorem strain_le (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d a : N M) (v : ∀ i r, B i r ≤ z) (j : N M) (r : Real M) :
    strain P X Y o d a z B j r ≤ square z := by
  have h : digitScore P X Y o d z j a r ≤ z :=
    (rank_spec p x y (digitTests x) _ z _ r).2
  exact rectangle (gap_le h (v j r)) (gap_le h (v j r))

theorem strain_past (o d a z : N M) (v : ∀ i r s, Y r = Y s → B i r = B i s) :
    past P X Y o d (strain P X Y o d a z B) := by
  intro i r s _ _ e g
  have h : digitScore P X Y o d z i a r = digitScore P X Y o d z i a s :=
    rank_fixed e g
  unfold strain
  rw [h,v _ _ _ e]

def Realized (P : Real M → Prop) (X Y : Real M → Real M) (o d a z : N M)
    (B : N M → Real M → N M) := spent X o d a (strain P X Y o d a z B)

def Penalty (P : Real M → Prop) (X Y : Real M → Real M) (o d a z : N M)
    (B : N M → Real M → N M) := reserve P X Y o d a z (strain P X Y o d a z B)

theorem penalty_formula (P : Real M → Prop) (X Y : Real M → Real M) (o d a z : N M)
    (B : N M → Real M → N M) (i : N M) (r : Real M) :
    Penalty P X Y o d a z B i r =
      weighted (IU823FO.cut z (digitScore P X Y o d z i a r))
        (square (gap (digitScore P X Y o d z i a r) (B i r))) := rfl

def Excess (P : Real M → Prop) (X Y : Real M → Real M) (o d a z : N M)
    (B : N M → Real M → N M) (c q m : N M) (r : Real M) :=
  P r ∧ tally (Realized P X Y o d a z B) m r ≤ weighted c (square z) ∧
    weighted q (cubeScale z) ≤ tally (Penalty P X Y o d a z B) m r

theorem penalty_tail (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d a : N M) (h : 0 < z) (u : Indices M B) (v : ∀ i r, B i r ≤ z)
    (t : ∀ i r s, Y r = Y s → B i r = B i s) (c q m : N M) :
    MassLE (Excess P X Y o d a z B c q m) P q (S c) := by
  have g := stopped_penalty ad p x y a z (weighted c (square z)) (weighted q (cubeScale z))
    (strainD p x y o d a z u) (strain_le p x y o d a v) (strain_past o d a z t) m
  have l := wt_positive h (wt_positive h h)
  rw [wt_comm q,← wt_s,wt_comm (S c),← wt_assoc] at g
  conv at g => arg 1; rw [wt_comm (cubeScale z) q]
  exact mass_scale_down l (refl _) g

end Stopping
end IU222FO.Decode
