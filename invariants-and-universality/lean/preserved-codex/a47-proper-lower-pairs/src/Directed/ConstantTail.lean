import Directed.MatchTwist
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
open PrefixGap
variable {g : Fn M}
variable {T₀ : N M → Real M → Real M}
open RR.Internal.Consumer Labels MaskRead

theorem residues (i : N M) :
    PrefixGap.residue i = 0 ∨ PrefixGap.residue i = 1 ∨ PrefixGap.residue i = 2 := by
  have t : PrefixGap.residue i < 3 := (Product.Letter.split_spec (three_pos _) i).1
  rcases (ltS.mp (show PrefixGap.residue i < S 2 from t)) with e|e
  · exact .inr (.inr e)
  rcases (ltS.mp (show PrefixGap.residue i < S 1 from e)) with e|e
  · exact .inr (.inl e)
  exact .inl ((ltS.mp (show PrefixGap.residue i < S 0 from e)).resolve_right (lt0 _))

theorem constant_tail (a : stops P₁ 0) (b : stops P₁ 1) (c : stops P₁ 2) :
    allHard P₁ ∨ allSoft P₁ := by
  obtain ⟨p,u⟩ := a
  obtain ⟨q,v⟩ := b
  obtain ⟨r,w⟩ := c
  let t := plus p (plus q r)
  have y (i) (l : S t ≤ i) (z : hard P₁ i) : hard P₁ (S i) := by
    apply Classical.byContradiction
    intro g
    obtain ⟨j,e⟩ := apart l
    rw [sp] at e
    rw [e] at z g
    rcases residues (S (plus t j)) with h|h|h
    · exact u _ (ll (leP _ _) (leP _ _)) ⟨h,z,g⟩
    · exact v _ (ll (leP _ _) (ll (leQ _ _) (leP _ _))) ⟨h,z,g⟩
    exact w _ (ll (leQ _ _) (ll (leQ _ _) (leP _ _))) ⟨h,z,g⟩
  by_cases z : ∃ i, S t ≤ i ∧ hard P₁ i
  · obtain ⟨i,l,h⟩ := z
    refine .inl ⟨i,fun n g => ?_⟩
    obtain ⟨j,e⟩ := apart g
    rw [e]
    apply IU823FO.D.ind (r:=fun j => hard P₁ (plus i j)) _ _ _ j
    · exact hardD _ ((Num.const i).add (Num.norm (V.root M)))
    · rw [p0];exact h
    intro j d
    rw [ps];exact y _ (ll l (leP _ _)) d
  exact .inr ⟨S t,fun i v h => z ⟨i,v,h⟩⟩

theorem constancy (ad : AD M) (R₀ : Rows B k Φ D₀) (a : TagD τ) (h : Inside f)
    (s : Predictor.Fits f k (signal Φ τ)) (w : Straight h k Y) :
    AE (fun x => ∀ i, i < k → ∃ z, z < k ∧ follows (trial h i x) (trial h z Y) ∧
      (allHard (trial h z Y) ∨ allSoft (trial h z Y))) := by
  have y := profile_stops ad R₀ a h s w
  apply ((realized_profiles ad h w).both ((y 0).both ((y 1).both (y 2)))).mono
  rintro x ⟨t,b,c,d⟩ i l
  obtain ⟨z,e,p⟩ := t i l
  exact ⟨z,e,p,constant_tail (b i l z p) (c i l z p) (d i l z p)⟩

end Binary

end Directed
