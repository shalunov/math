import Directed.BinaryApprox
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

theorem round_cover (a : Proper P₁) (s : Together P₁ P₁) (n ω : N M) :
    ∃ l, ∀ i, i < n → ∀ j, l ≤ j →
      bill P₁ (code P₁) j j ω i ≤ 64*(losses P₁ j ω i+1) := by
  let G := fun l i => ∀ j, l ≤ j → bill P₁ (code P₁) j j ω i ≤ 64*(losses P₁ j ω i+1)
  have d : SeqDef M G := by
    intro Γ A L I l i
    apply IU823FO.D.allN
    let j := Num.norm (V.last A)
    let p := P₁.numD j i.up
    let q := P₁.denD j i.up
    let W := Num.const (A:=A.up) ω
    exact (l.up.le j).imp ((chargeAtD p q (Num.const _) (divisorD P₁ i.up) W).le
      (timesD (Num.const _) ((scoreD p q W).add (Num.const _))))
  exact max_cover (k:=n) d (fun _ _ u _ v _ t => v _ (ll u t))
    (fun i _ => round_late a s i ω)

theorem rounding (a : Proper P₁) (s : Together P₁ P₁) (t : Trim P₁) :
    Comparable P₁ (code P₁) := by
  have p := proper_active a
  have q := proper_active (code_proper P₁)
  refine ⟨p,q,regularize p q s (code_smooth P₁) ?_⟩
  obtain ⟨b,z⟩ := t
  refine ⟨64*(b+1),fun n L => ?_⟩
  obtain ⟨l,r⟩ := round_cover a s n (pow n)
  obtain ⟨j,v,w⟩ := z n (plus L l)
  refine ⟨j,ll (leP _ _) v,?_⟩
  have u := losses_in P₁ j (pow n)
  have h := inside_const (M:=M) 1
  have g := inside_add u h
  have y : Inside (fun i => times 64 (plus (losses P₁ j (pow n) i) 1)) :=
    graph_exists (timesD (Num.const _) ((FnV.fixed g).call (Num.norm (V.root M))))
  have e := sigma_mono (n:=n) (bill_in P₁ (code P₁) j j (pow n)) y
    (fun i t => r i t j (ll (leQ _ _) v))
  rw [Energy.sigma_times _ g,sigma_add u h,show sigma n (fun _ => (1:N M)) = n from times_one _,
    mul_eq,plus_eq] at e
  apply ll e
  unfold budget at w
  apply pad _ _ _ (mul_lle 64 (add_bound w (pow_index n)))
  grind only

theorem binary_profiles (ad : AD M) (h : Inside f) (w : Straight h k Y) :
    AE (fun x => ∀ i, i < k → ∃ t, t < k ∧
      Comparable (trial h i x) (code (trial h t Y))) := by
  apply (cost_profiles ad h w).mono
  intro x q i l
  obtain ⟨t,b,z,r⟩ := q i l
  exact ⟨t,b,r.trans (rounding (trial_proper h _ _) (w.1 t b) z)⟩

end Binary

end Directed
