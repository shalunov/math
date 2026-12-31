import Directed.CircleCharge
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

def atRow (L i : N M) := IU823FO.look L i

theorem row_in (L : N M) : Inside (atRow L) :=
  graph_exists ((Num.const L).look (Num.norm (V.root M)))

def pair (n X Y : N M) := sigma n (fun i => atRow X i * atRow Y i)

theorem pairD {r : Γ → N M} (n : Num A r) (a : Num A p) (b : Num A q) :
    Num A (fun z => pair (r z) (p z) (q z)) :=
  let i := Num.norm (V.last A)
  sigmaD (F:=fun z i => atRow (p z) i * atRow (q z) i) n
    (timesD (a.up.look i) (b.up.look i))

def fan (n x y w i : N M) :=
  if i < n then x*atRow w i else y*atRow w (IU823FO.cut i n)
def branch (n x y w : N M) := IU823FO.tab (n+n) (fan n x y w)

theorem fanD {X Y W : Γ → N M} (n : Num A q) (a : Num A X) (b : Num A Y)
    (w : Num A W) (i : Num A p) :
    Num A (fun z => fan (q z) (X z) (Y z) (W z) (p z)) :=
  Num.cond (i.lt n) (timesD a (w.look i)) (timesD b (w.look (i.cut n)))

theorem branchD {X Y W : Γ → N M} (n : Num A q) (a : Num A X) (b : Num A Y)
    (w : Num A W) : Num A (fun z => branch (q z) (X z) (Y z) (W z)) :=
  (n.add n).tab (r:=fun z => fan (q z) (X z) (Y z) (W z))
    (fanD n.up a.up b.up w.up (Num.norm (V.last A)))

theorem fan_in (n a b w : N M) : Inside (fan n a b w) :=
  graph_exists (fanD (Num.const _) (Num.const _) (Num.const _) (Num.const _)
    (Num.norm (V.root M)))

theorem fan_left (a b w : N M) (h : i < n) :
    atRow (branch n a b w) i = a*atRow w i := by
  unfold atRow branch
  rw [look_tab (fan_in _ _ _ _) (show i < n+n from tll h (leP _ _)),fan,ite_eq_left h]
  rfl

theorem fan_right (a b w : N M) (h : i < n) :
    atRow (branch n a b w) (n+i) = b*atRow w i := by
  unfold atRow branch
  rw [look_tab (fan_in _ _ _ _) (show n+i < n+n from strictR _ h),fan,ite_eq_right (show ¬n+i < n from nlt (leP n i)),
    ←plus_eq,Listing.cut_plus]
  rfl

end Tensor

end Directed
