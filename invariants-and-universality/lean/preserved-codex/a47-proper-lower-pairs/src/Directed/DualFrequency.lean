import Directed.DualPeriods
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

def atom (k j : N M) := IU8114.sample (Product.binaryWord k j)

theorem atomD (a : Num A p) (b : Num A q) : RV A (fun z => atom (p z) (q z)) := by
  apply sampleD
  apply Num.pick (r:=fun z w => Level (p z) w ∧ number (p z) w = q z)
  let i := Num.norm (V.last A)
  exact (levelD a.up i).and ((rankD (sampleD i) a.up).eq b.up)

theorem atom_rank (h : j < pow k) : rank (atom k j) k = j := (Product.binary_spec h).2

def lost (f : Fn M) (Y : Real M) (i : N M) := ¬panel (f i) Y

def freq (f : Fn M) (i : N M) (Y : Real M) :=
  sigma i (fun j => if lost f Y j then 1 else 0)

def shares (f : Fn M) (i k j : N M) := pow (freq f i (atom k j))

def fee (g : Fn M) (k t j : N M) := if panel t (atom k j) then 0 else g j

theorem lostD (d : FnV A a₀) (u : RV A x) (b : Num A p) :
    D A (fun z => lost (a₀ z) (x z) (p z)) := (panelD (d.call b) u).neg

theorem freqD (d : FnV A a₀) (b : Num A p) (u : RV A x) :
    Num A (fun z => freq (a₀ z) (p z) (x z)) := by
  apply sigmaD (F:=fun z j => if lost (a₀ z) (x z) j then 1 else 0) b
  exact Num.cond (lostD d.up u.up (Num.norm (V.last A))) (Num.const _) (Num.const _)

theorem sharesD (d : FnV A a₀) (b : Num A p) (a : Num A q) :
    FnV A (fun z => shares (a₀ z) (p z) (q z)) :=
  stretchD (Num.const _) (freqD d.up b.up (atomD a.up (Num.norm (V.last A))))

theorem feeD (d : FnV A a₀) (a : Num A p) (t : Num A q) :
    FnV A (fun z => fee (a₀ z) (p z) (q z)) :=
  let j := Num.norm (V.last A)
  Num.cond (panelD t.up (atomD a.up j)) (Num.const _) (d.up.call j)

theorem shares_in (h : Inside f) (i k : N M) : Inside (shares f i k) :=
  (sharesD (A:=base M) (FnV.fixed h) (Num.const i) (Num.const k)).internal M.empty

theorem fee_in (h : Inside f) (k t : N M) : Inside (fee f k t) :=
  (feeD (A:=base M) (FnV.fixed h) (Num.const k) (Num.const t)).internal M.empty

theorem loss_in (h : Inside f) (Y : Real M) :
    Inside (fun i => if lost f Y i then (1 : N M) else 0) :=
  graph_exists (Num.cond (lostD (FnV.fixed h) (RV.const Y) (Num.norm (V.root M)))
    (Num.const _) (Num.const _))

theorem update (h : Inside f) (i k : N M) :
    shares f (S i) k =
      fun j => plus (shares f i k j) (fee (shares f i k) k (f i) j) := by
  funext j
  unfold shares freq fee
  rw [sigmaS (loss_in h _)]
  by_cases u : panel (f i) (atom k j)
  · simp only [lost,u,not_true,ite_false,ite_true,p0]
  simp only [lost,u,not_false_eq_true,ite_true,ite_false,plus_one,pow,stretch_s]

end Game

end Observation

end Directed
