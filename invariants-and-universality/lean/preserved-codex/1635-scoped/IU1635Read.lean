import IU1635Source
/-! Normalize each final Boolean graph to a matrix of small banks.
Read the scheduled matrix on the proper prefix and transport both
positive and negative signs across its projection. -/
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

def event {X : Type u} [Preorder X] (U : X → Prop) : PosetRO X :=
  ⨆ r : {r // U r}, condition r.val

theorem event_iff {X : Type u} [Preorder X] {p : X} {U : X → Prop} :
    condition p ≤ event U ↔ ∀ q ≤ p, ∃ t ≤ q, ∃ w, U w ∧ t ≤ w := by
  rw [condition_le_iff,event,roSet_iSup]
  constructor
  · intro h q hq
    obtain ⟨r,hr,w,hw⟩ := h q hq
    obtain ⟨t,ht,ht'⟩ := (lower_mem_double _ _).mp hw r le_rfl
    exact ⟨t,ht.trans hr,w.val,w.property,ht'⟩
  · intro h q hq
    obtain ⟨t,ht,w,hw,htw⟩ := h q hq
    exact ⟨t,ht,⟨w,hw⟩,(condition_le_iff _ _).mp (condition_mono htw)⟩

theorem transfer (h : ν.IsRegular) (i : T) {D : g.Full → Prop} {E : g.Before i → Prop}
    (up : ∀ a, D a → ∃ b, E b ∧ prior i a ≤ b)
    (down : ∀ b, E b → ∃ a, D a ∧ ∀ r, prior i r ≤ b → r ≤ a)
    (p : g.Full) :
    condition p ≤ event D ↔ condition (prior i p) ≤ event E := by
  rw [event_iff,event_iff]
  constructor
  · intro hd q hq
    obtain ⟨r,hr,he,_⟩ := joinBefore h i p q hq
    obtain ⟨t,ht,w,hw,htw⟩ := hd r hr
    obtain ⟨b,hb,hb'⟩ := up w hw
    exact ⟨prior i t,(prior_mono i ht).trans_eq he,b,hb,(prior_mono i htw).trans hb'⟩
  · intro he q hq
    obtain ⟨t,ht,w,hw,htw⟩ := he _ (prior_mono i hq)
    obtain ⟨r,hr,he',_⟩ := joinBefore h i q t ht
    obtain ⟨a,ha,ha'⟩ := down w hw
    exact ⟨r,hr,a,ha,ha' r (he'.trans_le htw)⟩

theorem edge_transfer (h : ν.IsRegular) (i : T) (p : g.Full) (z w : V) :
    condition p ≤ (g.head univ).edge z w ↔
    condition (prior i p) ≤ (g.head (Iio i)).edge z w := by
  apply transfer h i (D := fun r => r.val.2.graph.edge z w) (E := fun r => r.val.2.graph.edge z w)
  · exact fun a ha => ⟨prior i a,ha,le_rfl⟩
  · exact fun b hb => ⟨insert _ _ b.property.2,hb,fun _ hr =>
      ⟨hr.1,hr.2.1,fun _ he => (hr.2.2 he).1⟩⟩

theorem event_bank {X : Type u} [Preorder X] (cc : IU1635.CC X (succ ν)) (d : PosetRO X) :
    ∃ U : Set X, #U ≤ succ ν ∧ d = event (· ∈ U) := by
  obtain ⟨A,hA,hd,hp⟩ := signed_bank cc d
  let U := {p ∈ A | condition p ≤ d}
  refine ⟨U,(mk_le_mk_of_subset (sep_subset _ _)).trans hA,le_antisymm ?_
    (iSup_le fun z => z.property.2)⟩
  intro p hp'
  apply (condition_le_iff _ _).mp
  apply event_iff.mpr
  intro q hq
  obtain ⟨r,hr,u,hu,hru⟩ := hp q
  rcases hd u hu with h|h
  · exact ⟨r,hr,u,⟨hu,h⟩,hru⟩
  · exact (no_bottom r ((le_inf ((condition_mono (hr.trans hq)).trans ((condition_le_iff _ _).mpr hp'))
      ((condition_mono hru).trans h)).trans_eq inf_compl_eq_bot)).elim

namespace Script
variable (s : Script g)
local notation "C" => PosetRO g.Full

theorem read (h : Hyp (succ ν) θ ν) (cc : g.CC) (hs : s.Scheduled) (F : BooleanSimpleGraph C V) :
    ∃ i : T, ∀ (p : g.Full) (x y : V), x ≠ y →
      (condition p ≤ F.bit x y ↔ condition (prior i p) ≤ s.bit i x y) := by
  choose U hu hd using fun x y => event_bank (combined_cc h cc) (F.bit x y)
  let K (x y : V) := Subtype.val '' U x y
  obtain ⟨i,hi,he⟩ := hs K (fun x y => mk_image_le.trans (hu x y))
  have hlt (p : g.Full) (x y : V) (hx : x < y) :
      condition p ≤ F.bit x y ↔ condition (prior i p) ≤ s.bit i x y := by
    rw [hd,he x y hx]
    apply transfer h.reg i (D := fun r => r ∈ U x y) (E := fun r => r.val ∈ K x y)
    · intro a ha
      have hm : a.val ∈ K x y := mem_image_of_mem _ ha
      exact ⟨⟨a.val,hi _ _ _ hm,a.property.2⟩,hm,
        ⟨le_rfl,le_rfl,fun _ hz => ⟨hz,hi _ _ _ hm _ hz⟩⟩⟩
    · rintro b ⟨a,ha,he⟩
      refine ⟨a,ha,?_⟩
      intro r hr
      change r.val ≤ a.val
      rw [he]
      exact ⟨hr.1,hr.2.1,fun _ hz => (hr.2.2 hz).1⟩
  refine ⟨i,fun p x y hne => ?_⟩
  rcases hne.lt_or_gt with hx|hx
  · exact hlt p x y hx
  · rw [F.symm x y,show s.bit i x y = s.bit i y x from s.sym i x y]
    exact hlt p y x hx

theorem contextual {X : Type u} [Preorder X] {p : X} {a b : PosetRO X}
    (h : ∀ r ≤ p, condition r ≤ a → condition r ≤ b) :
    condition p ⊓ a ≤ condition p ⊓ b := by
  refine le_inf inf_le_left ?_
  apply le_of_positive_dense
  intro q hq
  obtain ⟨hp,ha⟩ := (roSet_inf _ _ _).mp hq
  obtain ⟨r,hr,hrp⟩ := (lower_mem_double _ _).mp hp q le_rfl
  exact ⟨r,hr,(condition_le_iff _ _).mp (h r hrp
    ((condition_mono hr).trans ((condition_le_iff _ _).mpr ha)))⟩

theorem signs (h : Hyp (succ ν) θ ν) (cc : g.CC) (hs : s.Scheduled) (F : BooleanSimpleGraph C V) :
    ∃ i : T, ∀ p : g.Full, ∀ x y z w, (i,.image x z) ∈ p.val.2.entries →
      (i,.image y w) ∈ p.val.2.entries → (x = y ↔ z = w) ∧
      condition p ⊓ F.bit x y = condition p ⊓ g.host.bit z w := by
  obtain ⟨i,he⟩ := s.read h cc hs F
  refine ⟨i,fun p x y z w hx hy => ?_⟩
  have hi := (s.images (p := p) hx hy).1
  refine ⟨hi,?_⟩
  by_cases hxy : x = y
  · rw [hxy,hi.mp hxy,F.loopless,g.host.loopless]
  have hz : z ≠ w := mt hi.mpr hxy
  have ht : g.host.bit z w = (g.head univ).edge z w := ite_eq_right hz
  rw [ht]
  have ht' (r : g.Full) (hr : r ≤ p) : condition r ≤ F.bit x y ↔
      condition r ≤ (g.head univ).edge z w := by
    rw [he r x y hxy,edge_transfer h.reg i r z w,← inf_eq_left,← inf_eq_left,
      (s.images (p := r) (hr.2.2 hx) (hr.2.2 hy)).2]
  exact (contextual fun r hr => (ht' r hr).mp).antisymm (contextual fun r hr => (ht' r hr).mpr)

end Script
end Gates
end IU1635
