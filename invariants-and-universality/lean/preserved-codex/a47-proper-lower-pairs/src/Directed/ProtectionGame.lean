import Directed.BinaryBudget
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

variable {a₀ b₀ : Γ → Fn M}

def rejects (f : Fn M) (z : Real M) := ∃ k, ∀ i, k < i → ¬panel (f i) z

def priced (σ : Real M → Real M) (f : Fn M) :=
  ∀ i, Thin (fun t => panel (f i) (σ t)) (ev (S i))

def ban (f : Fn M) (i : N M) := hi (f (S i))

def payoff (F : Obs M) (σ : Real M → Real M) (p q : Fn M) :=
  priced σ (ban p) ∧ ¬F (IU8111.outcome p q) (rejects (ban p))

theorem rejectsD (b : FnV A a₀) (r : RV A x) :
    D A (fun z => rejects (a₀ z) (x z)) := by
  apply D.exN
  apply D.allN
  let i := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.lt i).imp (panelD (b.up.up.call i) r.up.up).neg

theorem rejectsR (d : Inside f) : Region M (rejects f) := fun x => rejectsD (FnV.fixed d) x

theorem pricedD (u : MapD σ) (b : FnV A a₀) :
    D A (fun z => priced σ (a₀ z)) := by
  apply D.allN
  let i := Num.norm (V.last A)
  apply coverD (i.s.add i.s)
  exact panelD (b.up.call i).up.up (u (RV.view (V.last _)))

theorem banD (b : FnV A a₀) : FnV A (fun z => ban (a₀ z)) :=
  (b.up.call (Num.norm (V.last A)).s).hi

theorem outcomeD (a : FnV A a₀) (b : FnV A b₀) :
    RV A (fun z => IU8111.outcome (a₀ z) (b₀ z)) :=
  b.tape.join (FnV.tape (t:=fun z => responseBits (a₀ z))
    (a.up.call (Num.norm (V.last A)).s).lo)

theorem payoffD (d : Coded F) (u : MapD σ) : PayDef M (payoff F σ) := by
  intro Γ A G H v w
  let p := FnV.rd v
  let q := FnV.rd w
  apply (pricedD u (banD p)).and
  apply D.neg
  apply evaluation (Z:=fun z => rejects (ban (val M (G z)))) d (outcomeD p q)
  · intro a
    apply rejectsR
    exact graph_exists (((FnV.fixed (fnVal M _)).call (Num.norm (V.root M)).s).hi)
  exact rejectsD (banD p).up.up (RV.view (V.last _))

def exposedAll (s : Fn M) (i : N M) (z : Real M) :=
  ∃ R, panel (ban (runI s (bit R)) i) z

def escapesAll (s : Fn M) (z : Real M) :=
  ∃ k, ∀ i, k < i → ¬exposedAll s i z

theorem exposedD (h : Inside f) : ChoiceDef M (exposedAll f) := by
  intro Γ A _ _ i z
  apply D.exR
  let r := RV.view (V.last A)
  exact panelD ((banD (runID h r.bit)).call i.up) z.up

theorem escapesR (h : Inside f) : Region M (escapesAll f) := by
  intro Γ A _ z
  apply D.exN
  apply D.allN
  let i := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.lt i).imp (exposedD h i z.up.up).neg

end Observation

end Directed
