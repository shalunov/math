import Directed.IndependentPrice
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

def missed (h : Inside f) (i t r n : N M) (x y : Real M) :=
  ∃ L, ∀ j, L ≤ j → r*pow n < debit h i t j n x y

theorem missedD (h : Inside f) (i r : N M) (X Y : Real M) :
    SeqDef M (fun n t => missed h i t r n X Y) := by
  intro Γ A I T n t
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  let l := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact (l.le j).imp ((timesD (Num.const r) (stretchD (Num.const _) n.up.up)).lt
    (debitD h (Num.const i) t.up.up j n.up.up (RV.const X) (RV.const Y)))

theorem missed_more (h : Inside f) (p : m ≤ n) (a : missed h i t r m X Y) :
    missed h i t r n X Y := by
  obtain ⟨l,w⟩ := a
  refine ⟨l,fun j v => ?_⟩
  have a (x : Real M) (i : N M) : Live (trial h i x) j n := fun _ _ => wt_pos h _ _ _ _
  exact horizon_increases (a X i) (a Y t) p (w j v)

theorem no_recurrent (h : Inside f) (i t : N M)
    (v : ¬RecurrentBill (trial h i X) (trial h t Y)) (r : N M) :
    ∃ n, missed h i t r n X Y := by
  apply Classical.byContradiction
  intro b
  apply v
  refine ⟨r,fun n l => ?_⟩
  apply Classical.byContradiction
  intro w
  exact b ⟨n,l,fun j a => (total _ _).resolve_left fun y => w ⟨j,a,y⟩⟩

def Paired (h : Inside f) (k : N M) (x y : Real M) :=
  ∀ i, i < k → ∃ t, t < k ∧ RecurrentBill (trial h i x) (trial h t y)

theorem unmatched (h : Inside f) (p : 0 < d) (a : ¬Paired h k X Y) :
    ∃ n, ∀ m, n ≤ m → ∃ L, ∀ j, L ≤ j →
      density f d j m ≤ 4*energy h k d j m X Y := by
  obtain ⟨i,w⟩ := not_forall.mp a
  obtain ⟨l,t⟩ := not_imp.mp w
  let r := 4*k*(d*d)
  obtain ⟨n,b⟩ := max_cover (k:=k) (G:=fun n i' => missed h i i' r n X Y)
    (missedD h i r X Y) (fun _ _ a _ => missed_more h a)
    (fun u z => no_recurrent h i u (fun v => t ⟨u,z,v⟩) r)
  refine ⟨n,fun m e => ?_⟩
  let W := fun L z => ∀ j, L ≤ j → r*pow m < debit h i z j m X Y
  have g : SeqDef M W := by
    intro Γ A _ _ y z
    apply IU823FO.D.allN
    let j := Num.norm (V.last A)
    exact (y.up.le j).imp ((Num.const _).lt
      (debitD h (Num.const _) z.up j (Num.const _) (RV.const _) (RV.const _)))
  obtain ⟨L,q⟩ := max_cover (k:=k) g (fun _ _ u _ v _ a => v _ (ll u a))
    (fun z y => missed_more h e (b z y))
  exact ⟨L,fun j v => energy_far h l p (fun u y => le_of_lt (q u y j v))⟩

end Tensor

end Directed
