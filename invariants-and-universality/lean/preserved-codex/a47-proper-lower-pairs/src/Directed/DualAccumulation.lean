import Directed.DualOrders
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

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900

theorem trimmed (h : Inside f) (i k : N M) :
    shares (IU823FO.look (IU823FO.tab i f)) i k = shares f i k := by
  funext j
  unfold shares freq
  apply congrArg pow
  apply sigma_eq (loss_in (Product.lookIn _) _) (loss_in h _)
  intro m l
  by_cases v : panel (f m) (atom k j) <;> simp [lost,look_tab h l,v]

theorem bought (a : LocalPred M U₀)
    (w : ∀ g, Inside g → 0 < sigma (pow k) g → ∃ t, U₀ t ∧ t < k ∧ cheap n k g t)
    (i : N M) : U₀ (purchases U₀ n k i) ∧ purchases U₀ n k i < k ∧
      cheap n k (shares (purchases U₀ n k) i k) (purchases U₀ n k i) := by
  let f := purchases U₀ n k
  let z := iter 0 (put U₀ n k) i
  let g := shares f i k
  have h : Inside g := shares_in (purchases_in a n k) _ _
  have e : shares (IU823FO.look (cp i z)) i k = g := by
    unfold z
    rw [past_orders a]
    exact trimmed (purchases_in a n k) _ _
  have l : 0 < sigma (pow k) g := by
    have t := Binary.running h (Sle.mpr (pow_pos k))
    rw [sigmaS h,sigma0 h,zp] at t
    exact tll (show 0 < g 0 from pow_pos _) t
  have b : ∃ t, order U₀ n k i z t := by
    unfold order
    rw [e]
    exact w _ h l
  have p := (min_spec (P:=order U₀ n k i z)
    (fun t => orderD a n k (Num.const _) (Num.const _) t) b).1
  change U₀ (f i) ∧ f i < k ∧ cheap n k (shares (IU823FO.look (cp i z)) i k) (f i) at p
  rwa [e] at p

def totalFee (f : Fn M) (k i : N M) := sigma (pow k) (shares f i k)

theorem total_in (h : Inside f) (k : N M) : Inside (totalFee f k) :=
  graph_exists (sigmaD (Num.const _) (sharesD (FnV.fixed h) (Num.norm (V.root M)) (Num.const k)))

theorem total_start (h : Inside f) (k : N M) : totalFee f k 0 = pow k := by
  have e : shares f 0 k = fun _ => 1 := by
    funext j
    unfold shares freq
    rw [sigma0 (loss_in h _)]
    exact stretch_zero _
  rw [totalFee,e]
  exact times_one _

theorem total_step (h : Inside f) (k i : N M) :
    totalFee f k (S i) = totalFee f k i + sigma (pow k) (fee (shares f i k) k (f i)) := by
  unfold totalFee
  rw [update h,sigma_add (shares_in h _ _) (fee_in (shares_in h _ _) _ _)]
  rfl

theorem total_control (h : Inside f) (c : ∀ i, cheap n k (shares f i k) (f i)) :
    controlled (totalFee f k) n := by
  constructor
  · intro i j l
    obtain ⟨r,rfl⟩ := apart l
    have a := FnV.fixed (A:=base M) (total_in h k)
    apply D.ind (r:=fun t => totalFee f k i ≤ totalFee f k (plus i t))
      ((a.call (Num.const _)).le (a.call ((Num.const _).add (Num.norm (V.root M))))) _ _ r
    · rw [p0];exact refl _
    intro m e
    rw [ps,total_step h]
    exact ll e (leP _ _)
  intro i
  rw [total_step h]
  rw [show ∀ x y z : N M, x*(y+z)=x*y+x*z from fun _ _ _ => by grind only]
  exact add_bound (refl _) (c i)

end Game

end Observation

end Directed
