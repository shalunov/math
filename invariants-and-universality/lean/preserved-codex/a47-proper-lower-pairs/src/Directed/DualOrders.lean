import Directed.DualFrequency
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

def cheap (n k : N M) (g : Fn M) (t : N M) :=
  (16*pow (S (S n))) * sigma (pow k) (fee g k t) ≤ 9*sigma (pow k) g

def order (U : N M → Prop) (n k i w : N M) (t : N M) :=
  U t ∧ t < k ∧ cheap n k (shares (IU823FO.look (cp i w)) i k) t

def buy (U : N M → Prop) (n k i w : N M) := minim (order U n k i w)
def put (U : N M → Prop) (n k i w : N M) := cp (buy U n k i w) w
def purchases (U : N M → Prop) (n k i : N M) := buy U n k i (iter 0 (put U n k) i)

theorem cheapD (n : N M) (k : Num A p) (g : FnV A a₀) (t : Num A q) :
    D A (fun z => cheap n (p z) (a₀ z) (q z)) :=
  let m := stretchD (Num.const 1) k
  (timesD (Num.const (16*pow (S (S n)))) (sigmaD m (feeD g k t))).le
    (timesD (Num.const 9) (sigmaD m g))

theorem orderD (a : LocalPred M U₀) (n k : N M) (i : Num A p) (w : Num A q)
    (t : Num A r) : D A (fun z => order U₀ n k (p z) (q z) (r z)) :=
  let b : FnV A (fun z => IU823FO.look (cp (p z) (q z))) :=
    (i.cp w).up.look (Num.norm (V.last A))
  (a t).and ((t.lt (Num.const k)).and (cheapD n (Num.const k) (sharesD b i (Num.const _)) t))

theorem buyD (a : LocalPred M U₀) (n k : N M) (i : Num A p) (w : Num A q) :
    Num A (fun z => buy U₀ n k (p z) (q z)) :=
  minD (P:=fun z => order U₀ n k (p z) (q z))
    (orderD a n k i.up w.up (Num.norm (V.last A)))

theorem putD (a : LocalPred M U₀) (n k : N M) : Step (put U₀ n k) :=
  fun i w => (buyD a n k i w).cp w

theorem purchases_in (a : LocalPred M U₀) (n k : N M) : Inside (purchases U₀ n k) :=
  let i := Num.norm (V.root M)
  graph_exists (buyD a n k i (Num.iter (s:=fun _ => put U₀ n k) (Num.const _) i
    (putD a _ _ (Num.norm (V.last _)).up (Num.norm (V.last _)))))

theorem past_orders (a : LocalPred M U₀) (n k i : N M) :
    iter 0 (put U₀ n k) i = stack (purchases U₀ n k) i := by
  have b := purchases_in a n k
  apply D.ind (r:=fun j => iter 0 (put U₀ n k) j = stack (purchases U₀ n k) j) _ _ _ i
  · let j := Num.norm (V.root M)
    have h := Num.iter (s:=fun _ => put U₀ n k) (Num.const 0) j
      (putD a _ _ (Num.norm (V.last _)).up (Num.norm (V.last _)))
    exact (h.eq (j.tab (FnV.fixed b)).hi).congr (fun _ => by rw [IU823FO.tab,hi_cp])
  · rw [iter_zero _ (putD a n k)]
    exact (Product.stack_zero b).symm
  intro j e
  rw [iter_succ _ (putD a _ _),stack_s b,←e]
  rfl

end Game

end Observation

end Directed
