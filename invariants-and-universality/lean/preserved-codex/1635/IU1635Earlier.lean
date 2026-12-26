import IU1635Pending
/-! The full earlier-target restriction is an intermediate record only.
The actual witnesses for guest decisions are still strictly cut by
the station masks. This also works for consecutive station tops. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section
universe u
namespace IU1635.Gates.Script
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows ShelahActual
open DeltaCount (Stage)
open MixedSupport.Gate
variable {Λ θ ν : Cardinal.{u}} {g : Gates θ ν}
local notation "V" => Stage (succ ν)
local notation "T" => Stage θ
local notation "P" => Prep θ ν
local notation "B" => PosetRO P
local notation "Atom" => ExactAtom V
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
variable (s : Script g) {A : Set (Stage θ)}

def earlier (r : Data θ ν) (d : V) : Data θ ν :=
  ⟨firstGraphRestrict r.graph d,{u ∈ r.entries | u.2.targetVertex < d},
    (mk_le_mk_of_subset (sep_subset _ _)).trans_lt r.small⟩

def Inside (r : Data θ ν) := ∀ u ∈ r.entries, u.2.targetVertex ∈ r.graph.vertices

def Below (r : Data θ ν) (d : V) :=
  Inside r ∧ ∀ z ∈ r.graph.vertices, z < d

theorem earlier_extends {r w : Data θ ν} {d : V} (hr : Below r d) (hw : w ≤ r) :
    earlier w d ≤ r := by
  refine ⟨⟨fun z hz => ⟨hw.1.1 hz,hr.2 z hz⟩,?_⟩,fun u hu => ⟨hw.2 hu,hr.2 _ (hr.1 u hu)⟩⟩
  intro x hx y hy
  exact ⟨fun e => (hw.1.2 x hx y hy).mp e.2.2,fun e =>
    ⟨hr.2 x hx,hr.2 y hy,(hw.1.2 x hx y hy).mpr e⟩⟩

theorem earlier_below {r : Data θ ν} (hr : Inside r) (d : V) : Below (earlier r d) d :=
  ⟨fun u hu => ⟨hr u hu.1,hu.2⟩,fun _ h => h.2⟩

theorem allowed_owner {i : T} {x z : V} :
    printedAllowedValue (s.M i) x (check (L z)) ≤ s.owner i z := by
  refine inf_le_right.trans (iSup_le ?_)
  intro j
  apply iSup_le
  intro e
  apply le_iSup_of_le (⟨e.val,j.val,e.property⟩ : {e : V // ∃ j : V, e.toOrd.val = j.toOrd.val + 1})
  change beq _ _ ≤ printedHeightTest (s.M i) e.val z
  rw [printedHeightTest,beq_symm]

theorem slot {p : P} {i : T} {d : V} (h : condition p ≤ s.owner i d) :
    ∃ q ≤ p, ∃ e, condition q ≤ printedHeightTest (s.M i) e d := by
  obtain ⟨q,hq,e,he⟩ := condition_choose h
  exact ⟨q,hq,e.val,he⟩

theorem keep_earlier {t : T} {x y z d : V} {p : P} {r : Data θ ν}
    (hs : Ready s.real t x y p r) (ho : condition p ≤ s.owner t z) (hz : z ≤ d)
    (hx : x < z) (hy : y < z) {q : g.Before t} (hq : q.val = (p,cut t (earlier r d))) :
    condition q ≤ s.bit t x y ∨ condition q ≤ (s.bit t x y)ᶜ := by
  obtain ⟨u,hu,_,hd,hc⟩ := hs
  obtain ⟨c,hc',e,he⟩ := s.slot ho
  have hqu : q ≤ u := by
    change q.val ≤ u.val
    rw [hq]
    refine ⟨hu,le_trans ?_ (hc e z c hc' he hx hy)⟩
    exact ⟨firstGraphRestrict_nested _ hz,
      fun _ h => ⟨⟨h.1.1,(vertical_lt h).trans_le hz⟩,h.1.2⟩⟩
  exact hd.imp ((condition_mono hqu).trans) ((condition_mono hqu).trans)

theorem legal_earlier {p : g.OrderAt A} (hs : SourceComplete s.real p.val.1 p.val.2)
    (ht : Inside p.val.2) (d : V) : g.Legal p.val.1 (earlier p.val.2 d) := by
  apply legal_by_prefix
  intro t q hq
  let r := MixedSupport.Gate.read g (isLowerSet_Iio t) p
  have hr (x : Atom) (hx : (t,x) ∈ p.val.2.entries) :
      r.val ∈ g.one t x ∧ ∀ y, (t,y) ∈ p.val.2.entries → r.val ∈ g.two t x y :=
    p.property.2 t x hx
  have hv {x z : V} (hx : (t,.image x z) ∈ (earlier p.val.2 d).entries) :
      z ∈ q.val.2.graph.vertices := by
    rw [hq]
    exact ⟨ht _ hx.1,hx.2⟩
  intro a hx
  rw [← hq]
  constructor
  · cases a with
    | outside z => exact outside_one s.real q z
    | image x z =>
      have h := (one_test_iff s.real r x z).mp (hr _ hx.1).1
      apply (one_test_iff s.real q x z).mpr
      rw [hq]
      exact h
  intro b hy
  have ha := (hr _ hx.1).2 _ hy.1
  cases a with
  | outside z =>
    cases b with
    | outside w => exact outside_outside s.real q z w
    | image y w => exact (outside_image s.real q z y w).mpr ((outside_image s.real r z y w).mp ha)
  | image x z =>
    cases b with
    | outside w => exact (image_outside s.real q x z w).mpr ((image_outside s.real r x z w).mp ha)
    | image y w =>
      have h := (image_test_iff s.real r x y z w (ht _ hx.1) (ht _ hy.1)).mp ha
      apply (image_test_iff s.real q x y z w (hv hx) (hv hy)).mpr
      refine ⟨h.1,?_⟩
      have h₁ := (one_test_iff s.real r x z).mp (hr _ hx.1).1
      have h₂ := (one_test_iff s.real r y w).mp (hr _ hy.1).1
      have hm : condition p.val.1 ≤ s.owner t (max z w) := by
        rcases le_total z w with h|h
        · rw [max_eq_right h]
          exact h₂.2.trans (s.allowed_owner (x := y))
        rw [max_eq_left h]
        exact h₁.2.trans (s.allowed_owner (x := x))
      have hd := s.keep_earlier (hs hx.1 hy.1) hm (max_le (le_of_lt hx.2) (le_of_lt hy.2))
        (h₁.1.trans_le (le_max_left _ _)) (h₂.1.trans_le (le_max_right _ _)) hq
      have hrq : r ≤ q := by
        change r.val ≤ q.val
        rw [hq]
        exact ⟨le_rfl,⟨fun _ e => e.1,fun _ e _ f =>
          ⟨fun a => ⟨e.2,f.2,a⟩,fun a => a.2.2⟩⟩,fun _ e => ⟨e.1.1,e.2⟩⟩
      have he : q.val.2.graph.edge z w ↔ p.val.2.graph.edge z w := by
        rw [hq]
        exact ⟨fun a => a.2.2,fun a => ⟨hx.2,hy.2,a⟩⟩
      rw [he]
      exact prior_sign hrq h.2 hd

end IU1635.Gates.Script
