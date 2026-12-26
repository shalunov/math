import IU1635Comparison

/-! Proper-prefix bookkeeping and the two local steps from Sh:175a.
All choices of station, graph name, signed tests and cuts are linked.
The inputs to bookkeeping are small sets of raw conditions, before
legality has been evaluated. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}
open ShelahActual
local notation "V" => Stage (succ ν)
local notation "T" => Stage θ
local notation "P" => Prep θ ν
local notation "B" => PosetRO P
local notation "Atom" => ExactAtom V
namespace Gates
variable {g : Gates θ ν}

local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

structure Script (g : Gates θ ν) where
  H : T → Name B
  M : ∀ i, V → ActualStation (H i)
  R : ∀ i, Name (PosetRO (g.Before i))
  trans : ∀ i, NamedTransitive (H i)
  station : ∀ i, ∃ (I : Type u) (params : I → Name B), ∀ j : V,
    ActualStationExtension (H i) params i j (fun k => M i k.val) (M i j)
  sym : ∀ i (x y : V), checkedGraphRead (succ ν).ord (succ ν).ord (R i) x y =
      checkedGraphRead (succ ν).ord (succ ν).ord (R i) y x
  refl : ∀ i (x : V), checkedGraphRead (succ ν).ord (succ ν).ord (R i) x x = ⊤
  tests : ∀ i (p : g.Before i),
    (∀ a : Atom, p.val ∈ g.one i a ↔
      condition p ≤ stageOneTest (g.head (Iio i)) (M i) a) ∧
    ∀ a b : Atom, p.val ∈ g.two i a b ↔
      condition p ≤ stageTwoTest (g.head (Iio i)) (R i) a b

namespace Script
variable (s : Script g)
include s in
theorem signed : g.Signed := by
  exact fun i => ⟨s.H i,s.M i,s.R i,s.trans i,s.station i,s.sym i,s.refl i,s.tests i⟩

def bit (i : T) (x y : V) := checkedGraphRead (succ ν).ord (succ ν).ord (s.R i) x y

def Scheduled : Prop :=
  ∀ K : V → V → Set (P × Data θ ν), (∀ x y, #(K x y) ≤ succ ν) →
    ∃ i : T, (∀ x y, ∀ d ∈ K x y, ∀ z ∈ d.2.entries, z.1 < i) ∧
      ∀ x y, x < y → s.bit i x y = ⨆ p : {p : g.Before i // p.val ∈ K x y}, condition p.val

def truncation (p : P) (a : Data θ ν) (d : V) : Data θ ν :=
  ⟨firstGraphRestrict a.graph d,
    {u ∈ a.entries | condition p ≤
      strictNamedStationCut (printedHeightTest (s.M u.1)) u.2.targetVertex d},
    (mk_le_mk_of_subset (sep_subset _ _)).trans_lt a.small⟩

def DTwo (a : g.Full) : Prop :=
  (∀ d : V, ∀ p ≤ a.val.1, g.Legal p (s.truncation p a.val.2 d)) ∧
  ∀ (i : T) (x y z w : V), (i,.image x z) ∈ a.val.2.entries → (i,.image y w) ∈ a.val.2.entries →
    ∀ (e d : V) (p : P), p ≤ a.val.1 → condition p ≤ printedHeightTest (s.M i) e d →
      x < d → y < d → ∀ r : g.Before i,
        r.val = (p,cut i (s.truncation p a.val.2 d)) →
        condition r ≤ s.bit i x y ∨ condition r ≤ (s.bit i x y)ᶜ

def owner (i : T) (z : V) : B := ⨆ e : {e : V // ∃ j : V, e.toOrd.val = j.toOrd.val + 1},
  printedHeightTest (s.M i) e.val z

def Prepared (a : g.Full) : Prop :=
  s.DTwo a ∧
  (∀ u ∈ a.val.2.entries, u.2.targetVertex ∈ a.val.2.graph.vertices) ∧
  (∀ i ∈ Prod.fst '' a.val.2.entries, ∀ z ∈ a.val.2.graph.vertices,
    (∃ x, (i,.image x z) ∈ a.val.2.entries) ∨ (i,.outside z) ∈ a.val.2.entries) ∧
  (∀ i ∈ Prod.fst '' a.val.2.entries, ∀ j ∈ Prod.fst '' a.val.2.entries, i ≠ j →
    ∀ z : V, z ∉ a.val.2.graph.vertices → condition a.val.1 ≤ (s.owner i z ⊓ s.owner j z)ᶜ) ∧
  (∀ i x z, (i,.image x z) ∈ a.val.2.entries →
    ∀ y < z, y ∉ a.val.2.graph.vertices →
      condition a.val.1 ≤ (printedAllowedValue (s.M i) x (check (L y)))ᶜ)

def Marking : Prop := ∀ p : g.Full, ∃ q ≤ p, s.Prepared q

def Clean (a b : Data θ ν) : Prop :=
  (∀ x ∈ a.graph.vertices ∩ b.graph.vertices, ∀ y ∈ a.graph.vertices ∩ b.graph.vertices,
    a.graph.edge x y ↔ b.graph.edge x y) ∧
  ∀ i : T,
    (∀ x y z w, (i,.image x z) ∈ a.entries ∪ b.entries →
      (i,.image y w) ∈ a.entries ∪ b.entries → (x = y ↔ z = w)) ∧
    ∀ x z, (i,.image x z) ∈ a.entries ∪ b.entries → (i,.outside z) ∉ a.entries ∪ b.entries

/-- The pair step of 1.16 after the delta-system selection. -/
def Amalgamation : Prop :=
  ∀ a b : g.Full, s.Prepared a → s.Prepared b → Clean a.val.2 b.val.2 →
    ∀ p : P, p ≤ a.val.1 → p ≤ b.val.1 →
    ∃ q ≤ p, ∃ w : Data θ ν, w ≤ a.val.2 ∧ w ≤ b.val.2 ∧ g.Legal q w

end Script
end Gates

def Producer (θ ν : Cardinal.{u}) : Prop :=
  ∃ (g : Gates θ ν) (s : g.Script), s.Scheduled ∧ s.Marking ∧ s.Amalgamation
end IU1635
