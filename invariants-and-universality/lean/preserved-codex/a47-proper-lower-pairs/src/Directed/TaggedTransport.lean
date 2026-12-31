import Directed.ActualTrack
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


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {D₀ E R₀ S₀ : Real M → Prop} {L r : N M}
variable {R : N M → N M → Real M → Prop} {P₀ : N M → Prop} {Q₀ : N M → N M → Prop}
variable {G₀ : Real M → Real M} {g₀ : Fn M} {U₀ : N M → N M → Real M → Prop}
variable {τ : N M → Real M → N M} {p₀ : N M → Real M → N M → N M}

variable {φ : Real M → Real M}

def Coherent (F : Real M → Real M) (k : N M) (τ : N M → Real M → N M)
    (h : Inside f) (x y : Real M) :=
  ∀ i j, i < k → j < k → degree (column (F x) i) = degree (column (F y) j) →
    LimitedBill (actualTrack h i (signal F τ i x) x) (actualTrack h j (signal F τ j y) y)

theorem coherentD (a : MapD F) (u : TagD τ) (h : Inside f) (k : N M)
    (v : RV A x) (w : RV A y) :
    IU823FO.D A (fun z => Coherent F k τ h (x z) (y z)) := by
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  let c := v.up.up
  let d := w.up.up
  exact (i.lt (Num.const k)).imp ((j.lt (Num.const k)).imp
    (((V.degree (columnD (a c) i)).eq (V.degree (columnD (a d) j))).imp
      (actualBillD h h i j (signalD a u i c) (signalD a u j d) c d)))

theorem tagged_transport (ad : AD M) (p : PrefixAction φ) (a : MapD F) (u : TagD τ)
    (h : Inside f) (s : Fits f k (signal F τ)) :
    AE (fun x => Coherent F k τ h x (φ x)) := by
  let P := fun v x => lo v < k → hi v < k →
    degree (column (F x) (lo v)) = degree (column (F (φ x)) (hi v)) →
    LimitedBill (actualTrack h (lo v) (signal F τ (lo v) x) x)
      (actualTrack h (hi v) (signal F τ (hi v) (φ x)) (φ x))
  have d : ChoiceDef M P := fun v x =>
    (v.lo.lt (Num.const k)).imp ((v.hi.lt (Num.const k)).imp
      (((V.degree (columnD (a x) v.lo)).eq (V.degree (columnD (a (p.field x)) v.hi))).imp
        (actualBillD h h v.lo v.hi (signalD a u v.lo x)
          (signalD a u v.hi (p.field x)) x (p.field x))))
  have q (v) : AE (P v) := by
    by_cases z : lo v < k ∧ hi v < k
    · have t := transport_change ad p (F:=signal F τ (lo v)) (G₀:=signal F τ (hi v))
        (fun x => signalD a u (Num.const _) x) (fun x => signalD a u (Num.const _) x)
        (raw_row h s z.1) (raw_row h s z.2) (fun _ => leP _ _) (fun _ => leP _ _)
      exact t.mono fun x b _ _ e =>
        b ((signal_degree _ _ _ _).trans (e.trans (signal_degree _ _ _ _).symm))
    exact (random_ae (sample v)).mono fun _ _ c w => (z ⟨c,w⟩).elim
  apply (all_fair ad d q).mono
  intro x t i j
  simpa only [P,lo_cp,hi_cp] using t (cp i j)

end Predictor

end Directed
