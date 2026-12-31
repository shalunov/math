import Directed.PauseTiers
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

def prior (i w : N M) := atom i (hi (hi (hi w)))

def drive (f : Fn M) (X : Real M) (i w : N M) :=
  if i = pointer (prior i w) (depthAt i) then tier f (pointer X (depthAt i)) else 0

def driveStep (f : Fn M) (X : Real M) (i w : N M) :=
  let p := drive f X i w
  cp w (cp p (moveII f i w p))

def notes (f : Fn M) (X : Real M) := iter 0 (driveStep f X)
def query (f : Fn M) (X : Real M) (i : N M) := drive f X i (notes f X i)
def report (f : Fn M) (X : Real M) (i : N M) := moveII f i (notes f X i) (query f X i)

theorem driveD (h : Inside f) (u : RV A x) (i : Num A p) (w : Num A q) :
    Num A (fun z => drive f (x z) (p z) (q z)) :=
  Num.cond (i.eq (pointerD (atomD i w.hi.hi.hi) i.lo.pred))
    ((FnV.fixed (tier_in h)).call (pointerD u i.lo.pred)) (Num.const 0)

theorem steering (h : Inside f) (u : RV A x) (i : Num A p) (w : Num A q) :
    Num A (fun z => driveStep f (x z) (p z) (q z)) :=
  let p := driveD h u i w
  w.cp (p.cp ((FnV.fixed h).call ((i.cp w).cp p)))

theorem notesD (h : Inside f) (u : RV A x) (i : Num A p) :
    Num A (fun z => notes f (x z) (p z)) :=
  Num.iter (s:=fun z => driveStep f (x z)) (Num.const 0) i
    (steering h u.up.up (Num.norm (V.last _)).up (Num.norm (V.last _)))

theorem reportD (h : Inside f) (u : RV A x) : FnV A (fun z => report f (x z)) :=
  let i := Num.norm (V.last A)
  let w := notesD h u.up i
  (FnV.fixed h).call ((i.cp w).cp (driveD h u.up i w))

theorem query_in (h : Inside f) (X : Real M) : Inside (query f X) :=
  let i := Num.norm (V.root M)
  graph_exists (driveD h (RV.const X) i (notesD h (RV.const X) i))

theorem report_in (h : Inside f) (X : Real M) : Inside (report f X) :=
  (reportD h (RV.const (A:=base M) X)).internal M.empty

theorem drive_history (h : Inside f) (X : Real M) (i : N M) :
    history (query f X) (report f X) i = notes f X i := by
  have d : Step (driveStep f X) := fun i w => steering h (RV.const _) i w
  exact hist_calc (query_in h X) (report_in h X)
    (graph_exists (notesD h (RV.const X) (Num.norm (V.root M))))
    (iter_zero _ d) (iter_succ _ d) i

theorem driven (h : Inside f) (X : Real M) : PlaysII f (query f X) (report f X) := by
  intro i
  rw [drive_history h]
  rfl

end Game

end Observation

end Directed
