import Directed.CostList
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

namespace PrefixGap
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
open Energy
variable {F G H₀ L U₀ V₀ : Real M → N M} {C₀ : Coins m} {φ ψ : Real M → Real M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {c : Coins m}
open Weight
open Wave
variable {A₁ A₂ B₁ B₂ : Weight c} {U₁ V₁ W₁ : Wave c}
open Product.Letter
variable {T₁ T₂ : Mirror M} {r r₁ r₂ : N M}

def variance (A : Weight c) (i : N M) := inner (A.proj i) (A.proj i)
def bill (A : Weight c) (i : N M) := expense A i (system M)
def lhs (A : Weight c) (i : N M) :=
  5*(variance A 1 + variance A 2) + 8*variance A i +
    16*(bill A (S i)+bill A (S (S i)))
def rhs (A : Weight c) (i : N M) :=
  5*(variance A (S i)+variance A (S (S i))) + 8*variance A 0 +
    16*(bill A 1+bill A 2)

theorem varianceD (F : Weight c) (h : Num A p) : Num A (fun z => variance F (p z)) :=
  let x := pointD c (Num.norm (V.last A))
  dotD c (f:=fun z => back c F.val (p z)) (g:=fun z => back c F.val (p z))
    (backD c F.read h.up x) (backD c F.read h.up x)

theorem billD (F : Weight c) (h : Num A p) : Num A (fun z => bill F (p z)) :=
  costD F h (system _)

theorem pair_step (A : Weight c) (k : N M) :
    5*((band A (S k)).sq+(band A (S (S k))).sq) ≤ 8*(band A k).sq +
      16*(cuts A (S k) (system M)+cuts A (S (S k)) (system M)) :=
  ll (next_pair A k) (add_bound (refl _) (mul_lle _
    (add_bound (cuts_mem _ _ _ (first_mem _)) (cuts_mem _ _ _ (second_mem _)))))

theorem telescope (F : Weight c) (n : N M) : lhs F n ≤ rhs F n := by
  apply D.ind (r:=fun j => lhs F j ≤ rhs F j) _ _ _ n
  · let j := Num.norm (V.root M)
    exact (((Num.const _).add (timesD (Num.const _) (varianceD F j))).add
      (timesD (Num.const _) ((billD F j.s).add (billD F j.s.s)))).le
        (((timesD (Num.const _) ((varianceD F j.s).add (varianceD F j.s.s))).add
          (Num.const _)).add (Num.const _))
  · exact refl _
  intro i h
  have a (i) : (band F i).sq + variance F (S i) = variance F i := band_sq F i
  have b (i) : cuts F i (system M) + bill F (S i) = bill F i := cost_drop _ _ _
  have a₀ := a i
  have a₁ := a (S i)
  have a₂ := a (S (S i))
  have b₁ := b (S i)
  have b₂ := b (S (S i))
  have t := add_bound h (pair_step F i)
  apply pad _ _ _ t
  unfold lhs rhs
  grind only

end PrefixGap

end Directed
