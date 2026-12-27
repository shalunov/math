import IU222TrackedCharge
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


variable {W D₀ D₁ : N M → N M → Real M → N M}

variable {R₀ R₁ : N M → N M → N M → Real M → N M}

def Bundle (M : Model.{u}) (R : N M → N M → N M → Real M → N M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {a z j : Γ → N M} {r : Γ → Real M},
    Num A a → Num A z → Num A j → RV A r → Num A (fun t => R (a t) (z t) (j t) (r t))

theorem Bundle.sum (v : Bundle M R₀) : Bundle M (fun a z => tally (R₀ a z)) := by
  intro Γ A a z i r p u x y
  exact Num.iter (s:=fun t j k => plus k (R₀ (a t) (z t) j (r t))) (Num.const _) x
    ((Num.norm (V.last A.up)).add (v p.up.up u.up.up (Num.norm (V.last A)).up y.up.up))

theorem Bundle.bank (v : Bundle M R₀) (a : N M) : Bank M (R₀ a) :=
  fun z i r => v (Num.const _) z i r

theorem bundle_strain (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d : N M) (u : Bank M W) :
    Bundle M (fun a z => strain P X Y o d a z (W z)) :=
  fun a z i r => let g := gapD (scoreD p x y o d z i a r) (u z i r)
                 weightedD g g

theorem bundle_debit (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d : N M) (u : Bank M W) :
    Bundle M (fun a => observed P X Y o d a W) :=
  Bundle.sum (R₀:=fun a z => Realized P X Y o d a z (W z)) (fun a z j r =>
    Num.cond (digitDef x (Num.const _) (Num.const _) j a r)
      (Num.const _) (bundle_strain p x y o d u a z j r))

theorem bundle_due (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d : N M) (u : Bank M W) :
    Bundle M (fun a => charged P X Y o d a W) :=
  Bundle.sum (R₀:=fun a z => Penalty P X Y o d a z (W z)) (fun a z j r =>
    weightedD (z.cut (scoreD p x y o d z j a r)) (bundle_strain p x y o d u a z j r))

theorem cappedBundleD (v : Bundle M R₀) {a c : Γ → N M} {r : Γ → Real M}
    (q : Num A a) (u : Num A c) (w : RV A r) :
    D A (fun t => Capped (R₀ (a t)) (c t) (r t)) := by
  let m := (Num.norm (V.last A)).up.up
  let i := (Num.norm (V.last A.up)).up
  let z := Num.norm (V.last A.up.up)
  exact D.allN (D.exN (D.allN ((i.le z).imp
    ((v q.up.up.up z m w.up.up.up).le (weightedD u.up.up.up (weightedD z z))))))

theorem dueBundleD (v : Bundle M R₁) : ChoiceDef M (fun a => CoBound (R₁ a)) := by
  intro Γ A a r p x
  let q := (Num.norm (V.last A)).up.up.up
  let m := (Num.norm (V.last A.up)).up.up
  let i := (Num.norm (V.last A.up.up)).up
  let z := Num.norm (V.last A.up.up.up)
  exact D.exN (D.allN (D.allN (D.exN ((i.le z).and
    ((v p.up.up.up.up z m x.up.up.up.up).lt (weightedD q (weightedD z (weightedD z z))))))))

theorem simultaneous_penalty (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d : N M) (u : Bank M W) (v : ∀ z i r, W z i r ≤ z)
    (t : ∀ z i r s, Y r = Y s → W z i r = W z i s) :
    AE M (fun r => ∀ a, controlled P (observed P X Y o d a W) (charged P X Y o d a W) r) := by
  refine codes_ae ad ?_ (fun a => penalty_ae ad p x y o d a u v t)
  intro Γ A a r q w
  exact (p w).imp ((D.exN (cappedBundleD (R₀:=fun a => observed P X Y o d a W)
    (bundle_debit p x y o d u) q.up (Num.norm (V.last _)) w.up)).imp
      (dueBundleD (R₁:=fun a => charged P X Y o d a W) (bundle_due p x y o d u) q w))

end Stopping
end IU222FO.Decode
