import Directed.TensorGap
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

def node (f : Fn M) (j : N M) (X : Real M) := sample (Cyl X (span f j))
def wt (f : Fn M) (i : N M) (X : Real M) (j n : N M) :=
  Predictor.overlap f j i (viewAt f j i X) (node f j X) n

theorem wtD {r : Γ → N M} (h : Inside f) (i : Num A p) (v : RV A x) (j : Num A q)
    (n : Num A r) : Num A (fun z => wt f (p z) (x z) (q z) (r z)) :=
  overlapD h j i (viewD h j i v) (sampleD (cylD v (spanD h j))) n

def trial (h : Inside f) (i : N M) (x : Real M) : Track M where
  num j n := wt f i x j (S n)
  den j n := wt f i x j n
  numD := fun j n => wtD h (Num.const _) (RV.const _) j n.s
  denD := fun j n => wtD h (Num.const _) (RV.const _) j n

theorem node_agree (f : Fn M) (j : N M) (X : Real M) :
    Agree X (node f j X) (span f j) := agreeCyl (sample_mem _)

theorem wt_pos (h : Inside f) (i : N M) (X : Real M) (j n : N M) :
    0 < wt f i X j n :=
  amount_pos (cellR h _ _ _) (cellL _ _ _ _ _ _ (node_agree f j X) rfl) _ _

theorem wt_cap (h : Inside f) (i : N M) (X : Real M) (j n : N M) :
    wt f i X j n ≤ pow (span f j) :=
  size_le (blockR (cellR h _ _ _) _ _) _

def key (f : Fn M) (d j : N M) := common d (pow (span f j))

theorem trial_good (h : Inside f) (p : 0 < d) (i : N M) (X : Real M) (j n : N M) :
    Good d (key f d j) (trial h i X) j n := fun l _ =>
  works_common p (wt_pos h i X _ _) (overlap_mono h _ _ _ _ (le_of_lt (next l))) (wt_cap h _ _ _ _)

theorem wt_agree (a : Agree X Y (span f j)) (i n : N M) :
    wt f i X j n = wt f i Y j n := by
  unfold wt node
  rw [cyl_eq a,view_agree (a.mono (leQ _ _))]

theorem wt_actual (v : viewAt f j i X = Cyl Y j) (l : n ≤ j) :
    wt f i X j n = Predictor.overlap f j i (Cyl Y j) X n := by
  rw [wt,v,overlap_move _ _ _ _ ((node_agree f j X).mono (ll l (leP _ _)))]

end Tensor

end Directed
