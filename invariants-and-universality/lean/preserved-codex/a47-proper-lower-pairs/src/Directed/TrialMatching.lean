import Directed.TrialBillD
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

def Permutes (k : N M) (π : Fn M) :=
  (∀ i, i < k → π i < k) ∧
  (∀ i j, i < k → j < k → π i = π j → i = j) ∧
  ∀ j, j < k → ∃ i, i < k ∧ π i = j

theorem permutesD {π : Γ → Fn M} (k : N M) (g : FnV A π) :
    IU823FO.D A (fun z => Permutes k (π z)) := by
  have a := Num.norm (V.last A)
  have b := Num.norm (V.last A.up)
  refine IU823FO.D.and ?_ (IU823FO.D.and ?_ ?_)
  · apply IU823FO.D.allN
    exact (a.lt (Num.const _)).imp ((g.up.call a).lt (Num.const _))
  · apply IU823FO.D.allN
    apply IU823FO.D.allN
    exact (a.up.lt (Num.const _)).imp ((b.lt (Num.const _)).imp
      (((g.up.up.call a.up).eq (g.up.up.call b)).imp (a.up.eq b)))
  apply IU823FO.D.allN
  apply IU823FO.D.imp (a.lt (Num.const _))
  apply IU823FO.D.exN
  exact (b.lt (Num.const _)).and ((g.up.up.call b).eq a.up)

theorem permutes_congr {g : Fn M} (u : Permutes k f) (e : ∀ i, i < k → g i = f i) :
    Permutes k g := by
  refine ⟨fun i h => (e i h).symm ▸ u.1 i h,fun i j h t y =>
    u.2.1 i j h t ((e i h).symm.trans (y.trans (e j t))),?_⟩
  intro j l
  obtain ⟨i,a,b⟩ := u.2.2 _ l
  exact ⟨i,a,(e i a).trans b⟩

theorem matching (l : Labels.Rows B k Φ D₀) (u : D₀ X) (v : D₀ Y)
    (e : degree (join B X) = degree (join B Y)) :
    ∃ π : Fn M, Inside π ∧ Permutes k π ∧ ∀ i, i < k →
      degree (Consumer.column (Φ X) i) = degree (Consumer.column (Φ Y) (π i)) := by
  let G := fun i j => j < k ∧ degree (Consumer.column (Φ X) i) =
    degree (Consumer.column (Φ Y) j)
  have d : SeqDef M G := fun i j => (j.lt (Num.const k)).and
    ((V.degree (Consumer.columnD (RV.const _) i)).eq (V.degree (Consumer.columnD (RV.const _) j)))
  let π := fun i => minim (G i)
  have w : Inside π := graph_exists (minD (P:=fun z => G (asN M z))
    (d (Num.norm (V.root M)).up (Num.norm (V.last _))))
  have a (i) (h : i < k) : G i (π i) :=
    (min_spec (SeqDef.row d i) (l.transfer _ _ u v e i h)).1
  refine ⟨π,w,⟨fun i h => (a i h).1,?_,?_⟩,fun i h => (a i h).2⟩
  · intro i j h t y
    exact l.unique _ u _ h _ t ((a i h).2.trans (y.symm ▸ (a j t).2.symm))
  intro j h
  obtain ⟨i,t,g⟩ := l.transfer _ _ v u e.symm j h
  exact ⟨i,t,l.unique _ v _ (a i t).1 _ h ((a i t).2.symm.trans g.symm)⟩

end Tensor

end Directed
