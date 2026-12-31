import Directed.PriceTrial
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

namespace Binary
open Predictor Tensor RR.Internal.Reading
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ c₁ c₂ : N M}
variable {P₁ P₂ : Track M} {D₀ : Real M → Prop} {Φ : Real M → Real M}
variable {τ : N M → Real M → N M} {S₀ : N M → Real M → Real M}

theorem untrimmed (h : Inside f) (Y : Real M) (u : ¬Trim (trial h t Y))
    (b : N M) : ∃ n L, ∀ j, L ≤ j → b*pow n < budget (trial h t Y) j (pow n) n := by
  obtain ⟨n,v⟩ := not_forall.mp (show ¬∀ n L, ∃ j, L ≤ j ∧
    budget (trial h t Y) j (pow n) n ≤ b*pow n from fun w => u ⟨b,w⟩)
  obtain ⟨L,w⟩ := not_forall.mp v
  exact ⟨n,L,fun j l => (total _ _).resolve_left fun z => w ⟨j,l,z⟩⟩

theorem trim_ae (ad : AD M) (h : Inside f) (i t : N M) (Y : Real M) :
    AE (fun x => LimitedBill (trial h i x) (trial h t Y) → Trim (trial h t Y)) := by
  by_cases u : Trim (trial h t Y)
  · exact (random_ae (blank M)).mono (fun _ _ _ => u)
  let E := fun b x => ¬promise h i t b x Y
  have d : ChoiceDef M E := fun b x => (promiseD h (Num.const _) (Num.const _) b x (RV.const _)).neg
  have w (b) : AE (E b) := by
    intro e
    obtain ⟨n,L,v⟩ := untrimmed h Y u (16*(b+2+3)*pow (S e))
    let P := fun j x => debit h i t j n x Y ≤ b * pow n
    have r : ChoiceDef M P := fun j x =>
      (debitD h (Num.const _) (Num.const _) j (Num.const _) x (RV.const _)).le (Num.const _)
    have q (j) (l : plus n L ≤ j) : Thin (P j) (S e) :=
      trial_price h (ll (leP _ _) l) i t b (S e) Y (le_of_lt (v j (ll (leQ _ _) l)))
    exact (late_thin ad r ⟨_,q⟩).sub (fun x a => (not_not.mp a) n)
  exact (all_fair ad d w).mono (by rintro x a ⟨b,g⟩;exact False.elim (a b g))

theorem trimD (h : Inside f) (Y : Real M) (t : Num A p) :
    IU823FO.D A (fun z => Trim (trial h (p z) Y)) := by
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  apply IU823FO.D.exN
  let b := (Num.norm (V.last A)).up.up.up
  let n := (Num.norm (V.last A.up)).up.up
  let L := (Num.norm (V.last A.up.up)).up
  let j := Num.norm (V.last A.up.up.up)
  let W := stretchD (Num.const 1) n
  apply IU823FO.D.and (L.le j)
  apply Num.le _ (timesD b W)
  apply sigmaD (F:=fun z => losses (trial h (p z.1.1.1.1) Y) (asN M z.2)
    (pow (asN M z.1.1.2))) n
  let i := Num.norm (V.last A.up.up.up.up)
  let a := t.up.up.up.up.up
  exact scoreD (wtD h a (RV.const _) j.up i.s) (wtD h a (RV.const _) j.up i) W.up

end Binary

end Directed
