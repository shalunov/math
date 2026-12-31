import Directed.PauseExpiry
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

def stakes (q : Fn M) (i : N M) := lo (q i)

def accurate (p q : Fn M) (X : Real M) :=
  ∀ i, i ≤ stakes q i ∧ p i ≤ stakes q i ∧ hi (q i) = rank X (S i)

def outlook (H : M.obj) (b : Fn M) (X : Real M) (g : Fn M) (Y : Real M) :=
  ∃ k, ∀ i, k < i → expiry H Y i ≤ g i ∨ collision H b Y i X

def scenario (D₀ : FullClass M) (H : M.obj) (p q : Fn M) :=
  ∃ X, accurate p q X ∧ ∀ z, ¬D₀ (outlook H (stakes q) X (val M z))

theorem stakesD (q : FnV A a₀) : FnV A (fun z => stakes (a₀ z)) :=
  (q.up.call (Num.norm (V.last _))).lo

theorem accurateD (u : FnV A a₀) (v : FnV A b₀) (t : RV A x) :
    D A (fun z => accurate (a₀ z) (b₀ z) (x z)) := by
  apply D.allN
  let i := Num.norm (V.last A)
  let s := v.up.call i
  exact (i.le s.lo).and (((u.up.call i).le s.lo).and (s.hi.eq (rankD t.up i.s)))

theorem outlookD (H : M.obj) (v : FnV A a₀) (t : RV A x) (d : FnV A b₀) (r : RV A y) :
    D A (fun z => outlook H (a₀ z) (x z) (b₀ z) (y z)) := by
  apply D.exN
  apply D.allN
  let i := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.lt i).imp
    (((expiryD H r.up.up i).le (d.up.up.call i)).or (collisionD H v.up.up r.up.up i t.up.up))

theorem scenarioD (a : classD D₀) (H : M.obj) :
    PayDef M (fun p q => ¬scenario D₀ H p q) := by
  intro Γ A g l p q
  apply D.neg
  apply D.exR
  let y := RV.view (V.last A)
  apply (accurateD (FnV.rd p.up) (FnV.rd q.up) y).and
  apply D.all
  apply D.neg
  have d : Coded (fun _ => D₀) := fun _ b => a b
  apply evaluation (A:=A.up.up) (F:=fun _ => D₀)
    (Z:=fun z => outlook H (stakes (val M (l z.1.1))) (view M z.1.2) (val M z.2)) d
    (RV.const (IU8114.sample 0))
  · intro z Γ A _ x
    exact outlookD H (stakesD (FnV.fixed (fnVal _ _))) (RV.const _) (FnV.fixed (fnVal _ _)) x
  exact outlookD H (stakesD (FnV.rd q.up.up.up.up)) y.up.up.up
    (FnV.rd (V.last A.up).up.up) (RV.view (V.last _))

end Game

end Observation

end Directed
