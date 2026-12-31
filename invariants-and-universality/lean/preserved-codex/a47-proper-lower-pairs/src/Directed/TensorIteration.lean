import Directed.TensorBounds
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
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ : N M}

def weigh (a b c f : Fn M) (W j : N M) := chargeAt (a j) (b j) (c j) (f j) W

theorem weigh_in (u : Inside a) (v : Inside b) (p : Inside c) (q : Inside f) (W : N M) :
    Inside (weigh a b c f W) :=
  let i := Num.norm (V.root M)
  graph_exists (chargeAtD ((FnV.fixed u).call i) ((FnV.fixed v).call i)
    ((FnV.fixed p).call i) ((FnV.fixed q).call i) (Num.const W))

def Valid (d k : N M) (a b : Fn M) (n : N M) := ∀ i, i < n → Works d k (a i) (b i)

theorem simD (d k : N M) (u : Inside a) (v : Inside b) (w : Inside c) (t : Inside f)
    (r : Num A p) : Num A (fun z => similarity d k a b c f (p z)) :=
  pairD (stretchD (Num.const _) r) (vecD d k (FnV.fixed u) (FnV.fixed v) r)
    (vecD d k (FnV.fixed w) (FnV.fixed t) r)

theorem sim_self (e : 0 < d) (u : Inside a) (v : Inside b) (a₀ : Valid d k a b n) :
    similarity d k a b a b n = Lottery.volume (k*k) n := by
  apply D.ind (r:=fun j => j ≤ n → similarity d k a b a b j = Lottery.volume (k*k) j) _ _ _ n (refl _)
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const _)).imp ((simD d k u v u v j).eq (volumeD (Num.const _) j))
  · intro _
    rw [sim_zero _ _ u v u v,vol0]
  intro i h l
  rw [sim_step _ _ u v u v,kernel_self e (a₀ i (Sle.mp l)),h (le_of_lt (Sle.mp l)),volS]

theorem iterated (e : 0 < d) (u : Inside a) (v : Inside b) (w : Inside c) (t : Inside f)
    (a₀ : Valid d k a b n) (b₀ : Valid d k c f n) (W : N M) :
    Cost (d*d*W) (Lottery.volume (k*k) n) (similarity d k a b c f n)
      (sigma n (weigh a b c f W)+n) ∧
    Match (d*d*W) (Lottery.volume (k*k) n) (similarity d k a b c f n)
      (sigma n (weigh a b c f W)) := by
  have z := weigh_in u v w t W
  let R := fun j => Cost (d*d*W) (Lottery.volume (k*k) j) (similarity d k a b c f j)
      (sigma j (weigh a b c f W)+j) ∧
    Match (d*d*W) (Lottery.volume (k*k) j) (similarity d k a b c f j)
      (sigma j (weigh a b c f W))
  apply D.ind (r:=fun j => j ≤ n → R j) _ _ _ n (refl _)
  · let j := Num.norm (V.root M)
    let B := simD d k u v w t j
    let V := volumeD (Num.const (k*k)) j
    let H := sigmaD j (FnV.fixed z)
    let G := Num.const (A:=base M) (d*d*W)
    exact (j.le (Num.const _)).imp (((B.le V).and
      ((timesD G V).le ((timesD G B).add (timesD (timesD (Num.const _) V) (H.add j))))).and
      (((timesD B H).add (timesD (timesD (Num.const _) G) B)).le
        (timesD (timesD (Num.const _) G) V)))
  · intro _
    dsimp only [R]
    rw [vol0,sim_zero _ _ u v w t,sigma0 z,←plus_eq,p0]
    exact ⟨cost_init _,match_init _⟩
  intro i h l
  have a₁ := a₀ i (Sle.mp l)
  have b₁ := b₀ i (Sle.mp l)
  have y := h (le_of_lt (Sle.mp l))
  dsimp only [R]
  rw [volS,sim_step _ _ u v w t,sigmaS z,plus_eq,PrefixGap.succ_add,
    show sigma i (weigh a b c f W)+weigh a b c f W i + (1+i) =
      (sigma i (weigh a b c f W)+i)+(weigh a b c f W i+1) by grind only]
  refine ⟨cost_more y.1 (kernel_fee e a₁ b₁) (fee_upper e a₁ b₁ _),
    match_more y.2 (kernel_fee e a₁ b₁) ?_⟩
  apply pad _ _ _ (fee_lower e a₁ b₁ W)
  unfold weigh
  grind only

end Tensor

end Directed
