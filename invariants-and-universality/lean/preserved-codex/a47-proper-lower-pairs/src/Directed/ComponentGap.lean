import Directed.VectorFar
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


def squareGap (x y : N M) := IU823FO.cut (x*x+y*y) (2*(x*y))

theorem squareGap_eq (x y : N M) : 2*(x*y)+squareGap x y = x*x+y*y :=
  PrefixGap.sub_eq (ll (.inl (by grind only)) (young x y))

theorem squareGapD (u : Num A p) (v : Num A q) :
    Num A (fun z => squareGap (p z) (q z)) :=
  ((timesD u u).add (timesD v v)).cut (timesD (Num.const 2) (timesD u v))

theorem squareGap_in (u : Inside a) (v : Inside b) :
    Inside (fun i => squareGap (a i) (b i)) :=
  let j := Num.norm (V.root M)
  graph_exists (squareGapD ((FnV.fixed u).call j) ((FnV.fixed v).call j))

theorem squareSum_eq (u : Inside a) (v : Inside b) (n : N M) :
    2*sigma n (fun i => a i*b i) + sigma n (fun i => squareGap (a i) (b i)) =
      sigma n (fun i => a i*a i) + sigma n (fun i => b i*b i) := by
  rw [←sum_lmul _ (fnProd u v),
    ←sum_add (fnProd (inside_const 2) (fnProd u v)) (squareGap_in u v),
    ←sum_add (fnProd u u) (fnProd v v)]
  exact congrArg (sigma n) (funext (fun _ => squareGap_eq _ _))

theorem expand_gap (n x y : N M) :
    gap n x y = sigma n (fun i => squareGap (atRow x i) (atRow y i)) :=
  cancel ((gap_eq _ _ _).trans (squareSum_eq (row_in x) (row_in y) n).symm)

open Energy
variable {C₀ : Coins m}

def samples (F : Weight C₀) (i : N M) := F.val (point C₀ i)

theorem samples_in (F : Weight C₀) : Inside (samples F) := measured_in _ F.read

theorem expand_diff (F G : Weight C₀) :
    PrefixGap.diff F G = sigma m (fun i => squareGap (samples F i) (samples G i)) :=
  cancel ((diff_eq _ _).trans (squareSum_eq (samples_in F) (samples_in G) _).symm)

def coord (F : Weight C₀) (i : N M) : Weight C₀ where
  val x := atRow (F.val x) i
  read x := (F.read x).look (Num.const i)
  win x y a := by simp only [F.win x y a]

def change (n : N M) (F G : Weight C₀) :=
  sigma m (fun i => gap n (samples F i) (samples G i))

theorem split_change (F G : Weight C₀) (n : N M) :
    change n F G = sigma n (fun i => PrefixGap.diff (coord F i) (coord G i)) := by
  have h : Matrix (fun j i => squareGap (atRow (samples F j) i) (atRow (samples G j) i)) :=
    fun j i => squareGapD (((FnV.fixed (samples_in F)).call j).look i)
      (((FnV.fixed (samples_in G)).call j).look i)
  simp only [change,expand_gap,expand_diff]
  exact FirstJump.Internal.Estimates.interchange h _ _

end Tensor

end Directed
