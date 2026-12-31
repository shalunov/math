import Directed.PriceTail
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

def near (P Q : Track M) :=
  ∀ t, ∃ m, ∀ n, m ≤ n → ∃ l, ∀ j, l ≤ j → approx P Q n t j

theorem price_tail (a : Proper P₁) (b : Proper P₂) (s : Together P₁ P₁) (u : Together P₂ P₂)
    (z : LimitedBill P₁ P₂) : near P₁ P₂ := by
  intro t
  apply Classical.byContradiction
  intro g
  let r := (2*(2*t))*(2*(2*t))
  have w (α : N M) : ∃ n l, ∀ j, l ≤ j → high P₁ P₂ j n α r := by
    apply IU823FO.D.ind (r:=fun α => ∃ n l, ∀ j, l ≤ j → high P₁ P₂ j n α r) _ _ _ α
    · apply IU823FO.D.exN
      apply IU823FO.D.exN
      apply IU823FO.D.allN
      let n := (Num.norm (V.last (base M))).up.up
      let l := (Num.norm (V.last (base M).up)).up
      let j := Num.norm (V.last (base M).up.up)
      exact (l.le j).imp (highD P₁ P₂ j n (Num.norm (V.root M)).up.up.up _)
    · refine ⟨0,0,fun j _ => ?_⟩
      unfold high totalBill
      rw [sigma0 (bill_in _ _ _ _ _),show pow (0:N M) = 1 from stretch_zero 1]
      apply slack r
      grind only
    intro c h
    obtain ⟨m,l,v⟩ := h
    obtain ⟨n,y⟩ := not_forall.mp (show ¬∀ n, m ≤ n → ∃ L, ∀ j, L ≤ j → approx P₁ P₂ n t j
      from fun h => g ⟨m,h⟩)
    obtain ⟨d,e⟩ := not_imp.mp y
    obtain ⟨L,q⟩ := force_jump a b s u e
    exact ⟨S n,plus l L,fun j x => high_jump a b (high_more a b d (v _ (ll (leP _ _) x)))
      (q _ (ll (leQ _ _) x))⟩
  obtain ⟨c,h⟩ := z
  obtain ⟨n,l,y⟩ := w (S (r*(c+2)))
  obtain ⟨L,q⟩ := h n
  have v := y (plus l L) (leP _ _)
  unfold high at v
  have e := mul_lle r (q (plus l L) (leQ _ _))
  have f : S (r*(c+2))*pow n ≤ r*(c+2)*pow n := by
    apply pad _ _ _ (add_bound v (add_bound e (zle r)))
    grind only
  exact nlt (dropR (pow_pos n) f) (next _)

def follows (P Q : Track M) := LimitedBill P (code Q) ∧ near P (code Q)

theorem realized_profiles (ad : AD M) (h : Inside f) (w : Straight h k Y) :
    AE (fun x => ∀ i, i < k → ∃ t, t < k ∧ follows (trial h i x) (trial h t Y)) := by
  apply (w.2.both (binary_profiles ad h w)).mono
  intro x u i l
  obtain ⟨t,b,r⟩ := u.2 i l
  exact ⟨t,b,r.2.2,price_tail (trial_proper h i x) (code_proper _) (u.1.1 i l)
    (code_smooth _) r.2.2⟩

end Binary

end Directed
