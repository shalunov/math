import Directed.LotteryWin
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

/-- Failure of the weak dual bound at precision 2^(-n-2).
The response-free formulation only involves a definable set of clopens. -/
def dualFailure (M : Model.{u}) :=
  ∃ n : N M, ∃ U : N M → Prop, LocalPred M U ∧
    (∀ p, legal n p → ∃ t, offered p t ∧ ¬U t) ∧
    ∀ σ, MapD σ → ∃ t, U t ∧ Thin (fun x => ¬panel t (σ x)) (S (S (S n)))

/-- Illegal answers cause no issue at histories unreachable by legal
play. On an actual legal play the implication reduces to equality. -/
def force (f : Fn M) (n s t : N M) :=
  ∃ p, legal n p ∧ (offered p (moveII f n s p) → moveII f n s p = t)

theorem forceD (h : Inside f) (a : Num A p) (b : Num A q) (c : Num A r) :
    D A (fun z => force f (p z) (q z) (r z)) := by
  apply D.exN
  let i := Num.norm (V.last A)
  let t := (FnV.fixed h).call ((a.up.cp b.up).cp i)
  exact (legalD a.up i).and ((offeredD i t).imp (t.eq c.up))

theorem obstruction (h : Inside f) (n s : N M) (u : ¬dualFailure M) :
    ∃ σ, MapD σ ∧ ∀ t, Thin (fun x => ¬panel t (σ x)) (S (S (S n))) → force f n s t := by
  apply byContradiction
  intro a
  apply u
  refine ⟨n,fun t => ¬force f n s t,fun t => (forceD h (Num.const _) (Num.const _) t).neg,?_,?_⟩
  · intro p l
    by_cases e : offered p (moveII f n s p)
    · exact ⟨_,e,not_not.mpr ⟨p,l,fun _ => rfl⟩⟩
    exact ⟨_,⟨blank M,rfl⟩,not_not.mpr ⟨p,l,fun v => (e v).elim⟩⟩
  intro σ d
  exact byContradiction fun z => a ⟨σ,d,fun t k => byContradiction fun g => z ⟨t,g,k⟩⟩

def suitable (D₀ : FullClass M) (f : Fn M) (n s : N M) (V : Real M) :=
  D₀ (OpenAt V 0) ∧ ∀ t, (∀ y, ¬panel t y → OpenAt V 0 y) → force f n s t

theorem suitableD (h : Inside f) (a : classD D₀) :
    ChoiceDef M (fun i => suitable D₀ f (lo i) (hi i)) := by
  intro Γ A _ x i v
  have d : Coded (fun _ => D₀) := fun _ b => a b
  apply D.and
  · apply evaluation (F:=fun _ => D₀) (Z:=fun z => OpenAt (x z) 0) d (RV.const (IU8114.sample 0))
    · intro z
      exact openR _ _
    exact openD v.up.up (Num.const _) (RV.view (V.last _))
  apply D.allN
  let t := Num.norm (V.last A)
  apply D.imp _ (forceD h i.up.lo i.up.hi t)
  apply allR
  let x := RV.view (V.last A.up)
  exact (panelD t.up x).neg.imp (openD v.up.up (Num.const _) x)

end Game

end Observation

end Directed
