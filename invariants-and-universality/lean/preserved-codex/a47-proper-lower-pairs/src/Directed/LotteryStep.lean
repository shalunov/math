import Directed.LotteryDual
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

theorem suitable_family (ad : AD M) (dc : DC M) (a : classD D₀) (b : FilterLaw D₀)
    (u : ¬∃ τ, MapD τ ∧ AC (law τ) D₀) (r : ¬dualFailure M) (h : Inside f) :
    ∃ H, (∀ j, D₀ (OpenAt (entry M H j) 0)) ∧ ∀ i s, suitable D₀ f i s (entry M H (cp i s)) := by
  have l (j : N M) : ∃ V, suitable D₀ f (lo j) (hi j) V := by
    obtain ⟨σ,d,p⟩ := obstruction h (lo j) (hi j) r
    obtain ⟨V,v,w⟩ := small_compact ad dc a b u d (S (S (lo j)))
    exact ⟨V,v,fun t q => p _ (w.sub fun _ z => q _ z)⟩
  obtain ⟨H,w⟩ := real_choice ad (suitableD h a) l
  exact ⟨H,fun j => (w j).1,fun i s => by simpa only [lo_cp,hi_cp] using w (cp i s)⟩

def short (H : M.obj) (g : Fn M) (j : N M) (x : Real M) :=
  stage (entry M H j) 0 (g j) x

def slow (D₀ : FullClass M) :=
  ∃ H, (∀ j, D₀ (OpenAt (entry M H j) 0)) ∧ ∀ g, Inside g →
    ¬D₀ (fun x => ∃ k, ∀ j, k < j → short H g j x)

def chooseAt (f : Fn M) (H : M.obj) (g : Fn M) (i s p : N M) :=
  legal i p ∧ (offered p (moveII f i s p) →
    ∀ x, short H g (cp i s) x → ¬panel (moveII f i s p) x)

def request (f : Fn M) (H : M.obj) (g : Fn M) (i s : N M) := minim (chooseAt f H g i s)

theorem shortD (h : Inside b) (H : M.obj) : ChoiceDef M (short H b) :=
  fun j y => stageD (entryD (V.const H) j) (Num.const _) ((FnV.fixed h).call j) y

theorem chooseD (h : Inside f) (H : M.obj) (v : Inside b)
    (i : Num A p) (s : Num A q) (a : Num A r) :
    D A (fun z => chooseAt f H b (p z) (q z) (r z)) := by
  let t := (FnV.fixed h).call ((i.cp s).cp a)
  apply (legalD i a).and
  apply (offeredD a t).imp
  apply allR
  let y := RV.view (V.last A)
  exact (shortD v H (i.cp s).up y).imp (panelD t.up y).neg

theorem requestD (h : Inside f) (H : M.obj) (v : Inside b)
    (i : Num A p) (s : Num A q) : Num A (fun z => request f H b (p z) (q z)) :=
  minD (P:=fun z => chooseAt f H b (p z) (q z)) (chooseD h H v i.up s.up (Num.norm (V.last _)))

theorem chosen (h : Inside f) (v : Inside b)
    (q : ∀ i s, suitable D₀ f i s (entry M H (cp i s))) (i s : N M) :
    chooseAt f H b i s (request f H b i s) := by
  apply (min_spec (P:=chooseAt f H b i s) (fun a => chooseD h H v (Num.const _) (Num.const _) a) ?_).1
  let j := cp i s
  have l : Local (b j) (fun x => ¬short H b j x) :=
    fun x y g u t => u (stageL _ _ _ y x (fun i a => (g i a).symm) t)
  obtain ⟨t,e⟩ := encode (fun x => (shortD v H (Num.const j) x).neg) l
  obtain ⟨p,a,w⟩ := (q i s).2 t (fun y r => stage_open y (not_not.mp fun z => r ((e y).mpr z)))
  refine ⟨p,a,fun y x r => ?_⟩
  rw [w y,e]
  exact fun z => z r

end Game

end Observation

end Directed
