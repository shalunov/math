import IU1712Support
/-! Reindex the actual moves and counterexamples. No constraint is imposed on unused original Boolean inputs. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2800000
noncomputable section
universe u
namespace IU1712.Stock
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code IU1712.Join
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {J I : Type u} {K L X Y : ZFSet.{u}} {r v : Cardinal.{u}} {l : Levels r} {m : Arrow}
local notation "Alg" => PosetRO P
local notation "Vtx" => DeltaCount.Stage r
local notation "Matrix" => BooleanSimpleGraph Alg Vtx
local notation "Base" => ord r.ord
local notation "lab" => atOrd r.ord
local notation "Ext" => extension S.forcing G
local notation "Raw" => Relative.Code S.forcing
local notation "pc" => S.code.carrier
local notation "pt" => S.code.tag
variable (b : GroundZF S.M) (ac : OrdinalChoice S.M) (g : Generic S.forcing G)

variable {A : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)}
  {H : J → BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)}

def rebase (w : ∀ p, Move l m A H p) (u : Selected S (fun p => (w p).q)) (p : P) :
    Move l m A H p :=
  let d := w (u.source p)
  ⟨d.q,u.refines p,d.slot,d.f,d.valid⟩

def rebaseBad (w : ∀ p, Obstruction l m H p) (u : Selected S (fun p => (w p).q)) (p : P) :
    Obstruction l m H p :=
  let d := w (u.source p)
  ⟨d.q,u.refines p,d.guest,d.typed,d.bad⟩

def selectMove (b : GroundZF S.M) (ac : OrdinalChoice S.M) (w : ∀ p, Move l m A H p)
    (p : P) : Move l m A H p :=
  if h : Presented S (fun i => (w i).q) then
    rebase w (Classical.choice (chooseRefinements b ac (fun i => (w i).sub) (graphCode b h))) p
  else w p

def selectBad (b : GroundZF S.M) (ac : OrdinalChoice S.M) (w : ∀ p, Obstruction l m H p)
    (p : P) : Obstruction l m H p :=
  if h : Presented S (fun i => (w i).q) then
    rebaseBad w (Classical.choice (chooseRefinements b ac (fun i => (w i).sub) (graphCode b h))) p
  else w p

def editedPlan (b : GroundZF S.M) (ac : OrdinalChoice S.M) (w : Plan P l m J) : Plan P l m J :=
  ⟨w.hosts,w.typed,fun A a => selectMove (S := S) b ac (w.move A a)⟩

def editedBook (b : GroundZF S.M) (ac : OrdinalChoice S.M) (w : Book P l m v J) : Book P l m v J :=
  ⟨fun e => editedPlan (S := S) b ac (w.up e),
    fun e H a => selectBad (S := S) b ac (w.down e H a)⟩

theorem pickedMove (w : ∀ p, Move l m A H p) (h : Presented S (fun i => (w i).q)) :
    ∃ u : Selected S (fun i => (w i).q), selectMove (S := S) b ac w = rebase w u := by
  refine ⟨Classical.choice (chooseRefinements b ac (fun i => (w i).sub) (graphCode b h)),?_⟩
  funext p
  exact dite_eq_left h

theorem pickedBad (w : ∀ p, Obstruction l m H p) (h : Presented S (fun i => (w i).q)) :
    ∃ u : Selected S (fun i => (w i).q), selectBad (S := S) b ac w = rebaseBad w u := by
  refine ⟨Classical.choice (chooseRefinements b ac (fun i => (w i).sub) (graphCode b h)),?_⟩
  funext p
  exact dite_eq_left h

/- These names are chosen before G. They denote the literal internal
selector and the selected dense set, for every generic. -/
include b in
theorem selectionNames {q : P → P} (u : Selected S q) :
    ∃ f d : Raw, ∀ {G : Set S.forcing.Conditions}, Generic S.forcing G →
      f.get G = u.relation ∧ d.get G = S.groundSet (Set.range fun p => q (u.source p)) ∧
      ∃ p, S.iso (q (u.source p)) ∈ G := by
  exact ⟨Relative.Code.old b S.forcing u.inside,Relative.Code.old b S.forcing u.range_mem,
    fun {G} g => ⟨Relative.Code.old_get b _ g,Relative.Code.old_get b _ g,Selected.meets g u⟩⟩

end IU1712.Stock
end
