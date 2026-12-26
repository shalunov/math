import MixedVertical
import MixedGateSigns

/-! Strict cuts retain the signed decisions of the original proper
prefix. The second clause allows both target atoms to be absent from
the cut. No guest or row is re-chosen after restriction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1600000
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
variable {F : Realization g} {A : Set (Stage θ)} {p : g.OrderAt A} {b : Prep θ ν}

theorem prior_sign {U : Type u} [Preorder U] {r s : U} {a : PosetRO U} {f : Prop}
    (h : r ≤ s) (hs : Sign r a f) (hd : condition s ≤ a ∨ condition s ≤ aᶜ) :
    Sign s a f := by
  rcases hd with h'|h'
  · exact ⟨fun _ => h',fun hf => (incompatible_decided_signs r a
      ((condition_mono h).trans h') (hs.2 hf)).elim⟩
  · exact ⟨fun hf => (incompatible_decided_signs r a (hs.1 hf)
      ((condition_mono h).trans h')).elim,fun _ => h'⟩

theorem original_sign (hs : SourceComplete F p.val.1 p.val.2)
    (ht : ∀ u ∈ p.val.2.entries, u.2.targetVertex ∈ p.val.2.graph.vertices)
    {t : T} {x y z w : V} (hx : (t,.image x z) ∈ p.val.2.entries)
    (hy : (t,.image y w) ∈ p.val.2.entries) :
    ∃ u : g.Before t, p.val.1 ≤ u.val.1 ∧ cut t p.val.2 ≤ u.val.2 ∧
      Sign u (F.bit t x y) (p.val.2.graph.edge z w) ∧
      ∀ e d (c : P), c ≤ p.val.1 → condition c ≤ F.height t e d → x < d → y < d →
        vertical F c (cut t p.val.2) d ≤ u.val.2 := by
  obtain ⟨u,h1,h2,hd,hc⟩ := hs hx hy
  have h : read g (isLowerSet_Iio t) p ≤ u := ⟨h1,h2⟩
  exact ⟨u,h1,h2,prior_sign h (signed_prefix F p ht hx hy) hd,hc⟩

theorem strict (hs : SourceComplete F p.val.1 p.val.2)
    (ht : ∀ u ∈ p.val.2.entries, u.2.targetVertex ∈ p.val.2.graph.vertices)
    (ha : b ≤ p.val.1) (d : V) :
    g.Legal b (vertical F b p.val.2 d) := by
  apply legal_by_prefix
  intro t q hq
  let r := read g (isLowerSet_Iio t) p
  have hr (x : Atom) (hx : (t,x) ∈ p.val.2.entries) :
      r.val ∈ g.one t x ∧ ∀ y, (t,y) ∈ p.val.2.entries → r.val ∈ g.two t x y :=
    p.property.2 t x hx
  have hb : q.val.1 ≤ r.val.1 := (congrArg Prod.fst hq).trans_le ha
  have vert {x z : V} (hx : (t,.image x z) ∈ (vertical F b p.val.2 d).entries) :
      z ∈ q.val.2.graph.vertices := by
    rw [hq]
    exact ⟨ht _ hx.1,vertical_lt hx⟩
  intro a hx
  rw [← hq]
  constructor
  · cases a with
    | outside z => exact outside_one F q z
    | image x z =>
      have h := (one_test_iff F r x z).mp (hr _ hx.1).1
      exact (one_test_iff F q x z).mpr ⟨h.1,(condition_mono hb).trans h.2⟩
  intro c hy
  have hpair := (hr _ hx.1).2 _ hy.1
  cases a with
  | outside z =>
    cases c with
    | outside w => exact outside_outside F q z w
    | image y w => exact (outside_image F q z y w).mpr ((outside_image F r z y w).mp hpair)
  | image x z =>
    cases c with
    | outside w => exact (image_outside F q x z w).mpr ((image_outside F r x z w).mp hpair)
    | image y w =>
      have h := (image_test_iff F r x y z w (ht _ hx.1) (ht _ hy.1)).mp hpair
      apply (image_test_iff F q x y z w (vert hx) (vert hy)).mpr
      refine ⟨h.1,?_⟩
      obtain ⟨u,hu,_,hsign,hcut⟩ := original_sign hs ht hx.1 hy.1
      have hxz := ((one_test_iff F r x z).mp (hr _ hx.1).1).1
      have hyw := ((one_test_iff F r y w).mp (hr _ hy.1).1).1
      have hqu : q ≤ u := by
        change q.val ≤ u.val
        rw [hq]
        exact ⟨ha.trans hu,keeps_decision ha hx hy hxz hyw hcut⟩
      have he : q.val.2.graph.edge z w ↔ p.val.2.graph.edge z w := by
        rw [hq]
        exact ⟨fun e => e.2.2,fun e => ⟨vertical_lt hx,vertical_lt hy,e⟩⟩
      exact ⟨fun e => (condition_mono hqu).trans (hsign.1 (he.mp e)),
        fun ne => (condition_mono hqu).trans (hsign.2 (mt he.mpr ne))⟩

/-- The larger order is unchanged. Restriction first in the vertical
direction and then along the horizontal prefix returns the signed
source decision for the original guest. -/
theorem strict_source (hs : SourceComplete F p.val.1 p.val.2)
    (ht : ∀ u ∈ p.val.2.entries, u.2.targetVertex ∈ p.val.2.graph.vertices)
    (ha : b ≤ p.val.1) {t : T} {x y z w e d : V}
    (hx : (t,.image x z) ∈ p.val.2.entries) (hy : (t,.image y w) ∈ p.val.2.entries)
    (he : condition b ≤ F.height t e d) (hx' : x < d) (hy' : y < d) :
    ∃ q : g.OrderAt A, q.val = (b,vertical F b p.val.2 d) ∧
      Sign (read g (isLowerSet_Iio t) q) (F.bit t x y) (p.val.2.graph.edge z w) := by
  obtain ⟨u,hu,_,hsign,hcut⟩ := original_sign hs ht hx hy
  let q : g.OrderAt A := ⟨(b,vertical F b p.val.2 d),fun a h => p.property.1 a h.1,
    strict hs ht ha d⟩
  have hu' : read g (isLowerSet_Iio t) q ≤ u :=
    ⟨ha.trans hu,(vertical_before t F b p.val.2 d).trans (hcut e d b ha he hx' hy')⟩
  exact ⟨q,rfl,fun h => (condition_mono hu').trans (hsign.1 h),
    fun h => (condition_mono hu').trans (hsign.2 h)⟩

#print axioms strict
#print axioms strict_source
end MixedSupport.Gate
