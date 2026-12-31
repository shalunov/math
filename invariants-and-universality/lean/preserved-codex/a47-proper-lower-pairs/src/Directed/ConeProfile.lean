import Directed.Route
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

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

variable {L₀ : N M → Real M → Real M → Prop}

theorem freeze (ad : AD M) (d : ChoiceDef M L)
    (v : ∀ i X Y, degree X = degree Y → L i X → L i Y) :
    ∃ B, ∀ Y, TLe B Y → ∀ i, L i B ↔ L i Y := by
  let U₀ := fun i X => ∀ Y, TLe X Y → (L i X ↔ L i Y)
  have p : ChoiceDef M U₀ := by
    intro Γ A _ _ i x
    apply allR
    let y := RV.view (V.last A)
    exact (D.TLe x.up y).imp ((d i.up x.up).iff (d i.up y))
  have h (i) : ∃ X, U₀ i X := by
    by_cases u : ∀ X, ∃ Y, TLe X Y ∧ L i Y
    · obtain ⟨X,r⟩ := cone_of_cofinal ad _ (fun x => d (Num.const i) x) (v i) u
      exact ⟨X,fun Y t => ⟨fun _ => r Y t,fun _ => r X (TLe.refl _)⟩⟩
    obtain ⟨X,r⟩ := not_forall.mp u
    exact ⟨X,fun Y t => ⟨fun w => (r ⟨X,TLe.refl _,w⟩).elim,fun w => (r ⟨Y,t,w⟩).elim⟩⟩
  obtain ⟨G,r⟩ := real_choice ad p h
  exact ⟨bankTape M G,fun Y t i =>
    (r i _ (bank_le G i)).symm.trans (r i _ ((bank_le G i).trans t))⟩

open Predictor
def lookup (L₀ : N M → Real M → Real M → Prop) (i : N M) (B : Real M) :=
  approx (L₀ (lo i) B) (panel (lo (hi i))) (hi (hi i))

theorem lookupD (r : Precision L₀) : ChoiceDef M (lookup L₀) := by
  intro Γ A _ _ a b
  apply D.exR
  let w := RV.view (V.last A)
  apply (boundD w a.hi.hi.up).and
  apply allR
  let x := RV.view (V.last A.up)
  exact ((r a.lo.up.up b.up.up x).iff (panelD a.hi.lo.up.up x)).neg.imp
    (openD w.up a.hi.hi.up.up x)

/-- A countable family of internal events parametrized by degrees is
constant in the measure algebra on one cone. -/
theorem freeze_events (ad : AD M) (r : Precision L₀)
    (v : ∀ i X Y, degree X = degree Y → ∀ Z, L₀ i X Z ↔ L₀ i Y Z) :
    ∃ B, ∀ Y, TLe B Y → ∀ i, AE (fun Z => L₀ i B Z ↔ L₀ i Y Z) := by
  have h (i) (X Y : Real M) (e : degree X = degree Y) : lookup L₀ i X → lookup L₀ i Y := by
    unfold lookup
    rw [funext (fun z => propext (v (lo i) X Y e z))]
    exact id
  obtain ⟨B,t⟩ := freeze ad (lookupD r) h
  refine ⟨B,fun Y l i => distance_zero ad (fun z => r (Num.const i) (RV.const B) z) ?_⟩
  intro t₀ k
  simpa only [lookup,lo_cp,hi_cp] using t Y l (cp i (cp t₀ k))

end Observation

end Directed
