import IU222PenaltyNull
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

def controlled (P : Real M → Prop) (D₀ D₁ : N M → N M → Real M → N M) (r : Real M) :=
  P r → (∃ c, Capped D₀ c r) → CoBound D₁ r

theorem controlledD (p : Region M P) (h : Bank M D₀) (v : Bank M D₁) :
    Region M (controlled P D₀ D₁) := by
  intro Γ A r y
  exact (p y).imp ((D.exN (cappedD h (Num.norm (V.last _)) y.up)).imp (coBoundD v y))

theorem control_ae (ad : AD M) (p : Region M P) (h : Bank M D₀) (v : Bank M D₁)
    (w : ∀ z i j, i ≤ j → ∀ r, D₁ z i r ≤ D₁ z j r)
    (f : ∀ c q m z, 0 < z → MassLE (Trunc P D₀ D₁ c q m z) P q (S c)) :
    AE M (controlled P D₀ D₁) := by
  let J := fun c r => P r ∧ Capped D₀ c r ∧ ¬CoBound D₁ r
  have j : ChoiceDef M J := fun i r =>
    (p r).and ((cappedD h i r).and (coBoundD v r).neg)
  apply (raw_law ad (controlledD p h v)).mpr
  intro k
  apply (thin_sum ad (k:=k) j (fun c => no_unbounded ad p h v w (f c) _)).sub
  intro r u
  obtain ⟨p,e⟩ := not_imp.mp u
  obtain ⟨⟨c,a⟩,g⟩ := not_imp.mp e
  exact ⟨c,p,a,g⟩

def observed (P : Real M → Prop) (X Y : Real M → Real M) (o d a : N M)
    (W : N M → N M → Real M → N M) (z : N M) :=
  tally (Realized P X Y o d a z (W z))

def charged (P : Real M → Prop) (X Y : Real M → Real M) (o d a : N M)
    (W : N M → N M → Real M → N M) (z : N M) :=
  tally (Penalty P X Y o d a z (W z))

theorem grid_strain (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d a : N M) (u : Bank M W) :
    Bank M (fun z => strain P X Y o d a z (W z)) :=
  fun z i r => let g := gapD (scoreD p x y o d z i (Num.const _) r) (u z i r)
               weightedD g g

theorem grid_observed (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d a : N M) (u : Bank M W) : Bank M (observed P X Y o d a W) :=
  Bank.sum (W:=fun z => Realized P X Y o d a z (W z))
    (fun z j r => Num.cond (digitDef x (Num.const _) (Num.const _) j (Num.const _) r)
      (Num.const _) (grid_strain p x y o d a u z j r))

theorem grid_penalty (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d a : N M) (u : Bank M W) : Bank M (fun z => Penalty P X Y o d a z (W z)) :=
  fun z j r => weightedD (z.cut (scoreD p x y o d z j (Num.const _) r))
    (grid_strain p x y o d a u z j r)

theorem penalty_ae (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d a : N M) (u : Bank M W) (v : ∀ z i r, W z i r ≤ z)
    (t : ∀ z i r s, Y r = Y s → W z i r = W z i s) :
    AE M (controlled P (observed P X Y o d a W) (charged P X Y o d a W)) := by
  have e : Bank M (fun z => Penalty P X Y o d a z (W z)) := grid_penalty p x y o d a u
  exact control_ae ad p (grid_observed p x y o d a u) (Bank.sum (W:=fun z => Penalty P X Y o d a z (W z)) e)
    (fun z _ _ l => tally_mono (Bank.row (W:=fun z => Penalty P X Y o d a z (W z)) e z) l)
    (fun c q m z h => penalty_tail ad p x y o d a h (Bank.row u z) (v z) (t z) c q m)

end Stopping
end IU222FO.Decode
