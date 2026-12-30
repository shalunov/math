import B2SectionTruth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}

variable {E' : ZFCModel.{0}} {tasks : Set (copyRequest V)} {D' F' γ' T' U' d' : E'.obj}

structure exactProjections (V E : ZFCModel.{0}) (R γ T U : V.obj) (γ' T' U' : E.obj) : Prop where
  positive : ∀ x y, V.mem x (C V) → V.mem y (C V) →
    (ordinalProjection V γ T x y ↔ V.atPair R x y)
  negative : ∀ x y, V.mem x (C V) → V.mem y (C V) →
    (ordinalProjection V γ U x y ↔ ¬V.atPair R x y)
  covers : ∀ x y, E.mem x (C E) → E.mem y (C E) →
    ordinalProjection E γ' T' x y ∨ ordinalProjection E γ' U' x y
  disjoint : ∀ x y, E.mem x (C E) → E.mem y (C E) →
    ordinalProjection E γ' T' x y → ¬ordinalProjection E γ' U' x y

def pairedArenas (V E : ZFCModel.{0}) (tasks : Set (copyRequest V))
    (d γ T U : V.obj) (D F d' γ' T' U' : E.obj) :=
  arenaData V E tasks D F γ γ'
    (fun x y => sectionLevels V T y (V.app d x))
    (fun x y => sectionLevels E T' y (E.app d' x)) ∧
  arenaData V E tasks D F γ γ' (sectionLevels V U) (sectionLevels E U')

theorem pairedArenas.decide
    (h : pairedArenas V E' tasks d γ T U D' F' d' γ' T' U')
    (p : exactProjections V E' R γ T U γ' T' U')
    (b : branchAnswers V tasks) (m : moveAlphabet E' D' F')
    (q : dropped V d) (q' : dropped E' d') : won V R := by
  have pos := arenaData.positive (R := R) (t₁ := sectionLevels V T) (u₁ := sectionLevels E' T')
    h.1 b m q q' (fun x y i j w => (p.positive x y i j).mp (sectionLevels.passes.mp w))
  have neg := h.2.negative (R := R) b m
    (fun x y i j w => (p.negative x y i j).mp (sectionLevels.passes.mp w))
  exact decision_from_complementing_collapse
    (fun x y i j => (p.covers _ _ i j).imp sectionLevels.passes.mpr sectionLevels.passes.mpr) pos neg


end IU13B2.Dyadic.InternalTree.Loom
