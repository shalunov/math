import MixedSupportGateStage

/-! The owner's original station and name choices and the property
required of earlier deciding witnesses for strict vertical cuts. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace MixedSupport.Gate
open Set Order Cardinal Ordinal EastonGround EastonBV EastonBV.Name LockedRows ShelahActual IU1635
open DeltaCount (Stage)
variable {θ ν : Cardinal.{u}} {g : Gates θ ν}
local notation "T" => Stage θ
local notation "V" => Stage (succ ν)
local notation "P" => Prep θ ν
local notation "Atom" => ExactAtom V
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

structure Realization (g : Gates θ ν) where
  ambient : T → Name (PosetRO P)
  chain : ∀ t : T, V → ActualStation (ambient t)
  guest : ∀ t : T, Name (PosetRO (g.Before t))
  transitive : ∀ t, NamedTransitive (ambient t)
  actual : ∀ t, ∃ (I : Type u) (params : I → Name (PosetRO P)), ∀ j : V,
    ActualStationExtension (ambient t) params t j (fun k => chain t k.val) (chain t j)
  symmetric : ∀ t x y, checkedGraphRead (succ ν).ord (succ ν).ord (guest t) x y =
      checkedGraphRead (succ ν).ord (succ ν).ord (guest t) y x
  reflexive : ∀ t x, checkedGraphRead (succ ν).ord (succ ν).ord (guest t) x x = ⊤
  tests : ∀ t, Tests g t (chain t) (guest t)

theorem signed_iff : g.Signed ↔ Nonempty (Realization g) := by
  constructor
  · intro h
    choose K J Z hK hJ hs hr ht using h
    exact ⟨⟨K,J,Z,hK,hJ,hs,hr,ht⟩⟩
  · rintro ⟨F⟩ t
    exact ⟨F.ambient t,F.chain t,F.guest t,F.transitive t,F.actual t,F.symmetric t,F.reflexive t,F.tests t⟩

variable (F : Realization g)

def Realization.height (F : Realization g) (t : T) := printedHeightTest (F.chain t)

def Realization.bit (F : Realization g) (t : T) (x y : V) :=
  checkedGraphRead (succ ν).ord (succ ν).ord (F.guest t) x y

def vertical (a : P) (r : Data θ ν) (d : V) : Data θ ν where
  graph := firstGraphRestrict r.graph d
  entries := {u ∈ r.entries | condition a ≤ strictNamedStationCut (F.height u.1) u.2.targetVertex d}
  small := (mk_le_mk_of_subset (sep_subset _ _)).trans_lt r.small

def Ready (t : T) (x y : V) (a : P) (r : Data θ ν) : Prop :=
  ∃ w : g.Before t, a ≤ w.val.1 ∧ cut t r ≤ w.val.2 ∧
    (condition w ≤ F.bit t x y ∨ condition w ≤ (F.bit t x y)ᶜ) ∧
    ∀ e d (b : P), b ≤ a → condition b ≤ F.height t e d → x < d → y < d →
      vertical F b (cut t r) d ≤ w.val.2

def SourceComplete (a : P) (r : Data θ ν) : Prop :=
  ∀ {t x y z w}, (t,.image x z) ∈ r.entries → (t,.image y w) ∈ r.entries → Ready F t x y a r

end MixedSupport.Gate
