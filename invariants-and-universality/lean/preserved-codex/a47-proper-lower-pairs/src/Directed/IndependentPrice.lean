import Directed.EdgeUniform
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

namespace Tensor
open Predictor Product.PrimeRow
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 770000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ : N M}
open FirstJump.Internal.Estimates (Matrix singleton_sum)
open PrefixGap
variable {P₁ P₂ : Track M}

open Energy
variable {C₀ : Coins m}
open RR.Internal.Reading
variable {D₀ : Real M → Prop} {Φ : Real M → Real M} {τ : N M → Real M → N M}
variable {T₁ T₂ : Mirror M} {S₀ : N M → Real M → Real M}

theorem joint_index {α : Type u} (g : List α) (P : α → N M → Prop)
    (h : ∀ x ∈ g, ∃ b, ∀ n, b ≤ n → P x n) :
    ∃ b, ∀ n, b ≤ n → ∀ x ∈ g, P x n := by
  induction g with
  | nil => exact ⟨0,fun _ _ _ e => (List.not_mem_nil e).elim⟩
  | cons T g t =>
    obtain ⟨j,a⟩ := t (fun x l => h x (List.mem_cons_of_mem _ l))
    obtain ⟨i,w⟩ := h T (List.mem_cons_self ..)
    refine ⟨plus i j,fun n e x v => ?_⟩
    rcases List.mem_cons.mp v with rfl|l
    · exact w n (ll (leP _ _) e)
    exact a n (ll (leQ _ _) e) x l

theorem finite_price (h : Inside f) (p : 0 < k) (v : 0 < d)
    (a : ∀ T ∈ system M, Thin (fun x => steep h k d (exponent e k) n j x (T.run x))
      (exponent e k)) : Thin (large h k d n j) e := by
  obtain ⟨c,z⟩ := FirstJump.Internal.Estimates.widthCoins (span f j)
  let F := rows h k d n z
  exact price z F (pow n) (density_pos f d j n) e p (energy_bound h p v j n) a

theorem independent_price (ad : AD M) (R₀ : Labels.Rows B k Φ D₀)
    (u : TagD τ) (h : Inside f) (s : Predictor.Fits f k (Predictor.signal Φ τ))
    (p : 0 < k) (e : N M) :
    ∃ d, 0 < d ∧ ∀ n, ∃ L, ∀ j, L ≤ j → Thin (large h k d n j) e := by
  let E := fun (T : Mirror M) d n j =>
    Thin (fun x => steep h k d (exponent e k) n j x (T.run x)) (exponent e k)
  let P := fun T d => ∀ n, ∃ L, ∀ j, L ≤ j → E T d n j
  obtain ⟨b,l⟩ := joint_index (system M) P (fun T a =>
    eventual_steep ad p h T (ae_arranged ad R₀ u h s a) _)
  have z : 0 < S b := ltS.mpr (zle _)
  refine ⟨S b,z,fun n => ?_⟩
  obtain ⟨j,t⟩ := joint_index (system M) (fun T => E T (S b) n)
    (fun T a => l (S b) (le_of_lt (next _)) T a n)
  exact ⟨j,fun m b => finite_price h p z (t m b)⟩

end Tensor

end Directed
