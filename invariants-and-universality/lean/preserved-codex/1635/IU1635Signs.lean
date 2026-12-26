import IU1635Plan
/-! The five possible sources of signs in Sh:175a 1.16.
Use old bans to recover original images at protected vertices.
Compare a new sign to an old graph through the original D² witness. -/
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

namespace Plan
variable {s : Script g} {m : Plan s} {d z : Stage (succ ν)} {i j : Stage θ} {x y : Stage (succ ν)}

theorem on_side (b : Bool) (hi : i ∈ Prod.fst '' (m.a b).val.2.entries)
    (hz : z ∈ (m.a b).val.2.graph.vertices) (hx : (i,.image x z) ∈ m.moves) :
    (i,.image x z) ∈ (m.a b).val.2.entries := by
  rcases (m.marked b).2.2.1 i hi z hz with ⟨u,hu⟩|hn
  · have e := (m.inj hx ((m.side _).mpr ⟨b,hu⟩)).mpr rfl
    exact e.symm ▸ hu
  exact (m.safe hx ((m.side _).mpr ⟨b,hn⟩)).elim

theorem new_allowed (hx : (i,.image x d) ∈ m.moves) {p : P} (hp : p ≤ m.p) :
    x < d ∧ condition p ≤ printedAllowedValue (s.M i) x (check (L d)) := by
  obtain ⟨b,hb⟩ := (m.side _).mp hx
  have h := s.allowed (p := m.a b) hb
  exact ⟨h.1,(condition_mono (hp.trans (m.lower b))).trans h.2⟩

structure Place (m : Plan s) (d : V) where
  q : g.Full
  lower : q.val.1 ≤ m.p
  below : Below q.val.2 d
  past : m.Past q.val.2 d
  decides : ∀ {i x y z}, (i,.image x d) ∈ m.moves → (i,.image y z) ∈ q.val.2.entries →
    condition (prior i q) ≤ s.bit i x y ∨ condition (prior i q) ≤ (s.bit i x y)ᶜ

namespace Place
variable (f : Place m d)

theorem old_move (hi : i ∈ m.stages) (hz : z ∈ m.points) (hy : (i,.image y z) ∈ f.q.val.2.entries) :
    (i,.image y z) ∈ m.moves := by
  have h := (f.past z hz (f.below.2 _ (f.below.1 _ hy))).2.1
  by_cases he : ∃ v, (i,.image v z) ∈ m.moves
  · obtain ⟨v,hv⟩ := he
    have e := (s.images (p := f.q) hy (h (Or.inl ⟨hv,rfl⟩))).1.mpr rfl
    exact e.symm ▸ hv
  have ban : (i,.outside z) ∈ f.q.val.2.entries :=
    h (Or.inr ⟨i,⟨hi,fun x hx => he ⟨x,hx⟩⟩,rfl⟩)
  exact ((image_outside s.real (prior i f.q) y z z).mp
    ((f.q.property.2 i _ hy).2 _ ban) rfl).elim

theorem distinct (hx : (i,.image x d) ∈ m.moves) (hy : (i,.image y z) ∈ f.q.val.2.entries) :
    x ≠ y := by
  intro eq
  subst y
  obtain ⟨b,hb⟩ := (m.side _).mp hx
  have hz : z < d := f.below.2 _ (f.below.1 _ hy)
  by_cases h : z ∈ (m.a b).val.2.graph.vertices
  · exact hz.ne ((m.inj (f.old_move (mem_image_of_mem _ hx) (m.cover b h) hy) hx).mp rfl)
  exact incompatible_decided_signs _ _ (s.allowed (p := f.q) hy).2
    ((condition_mono (f.lower.trans (m.lower b))).trans ((m.marked b).2.2.2.2 i x d hb z hz h))

theorem side_sign (b : Bool) (hx : (i,.image x d) ∈ (m.a b).val.2.entries)
    (hy : (i,.image y z) ∈ (m.a b).val.2.entries) (hz : z < d)
    (hd : condition (prior i f.q) ≤ s.bit i x y ∨ condition (prior i f.q) ≤ (s.bit i x y)ᶜ) :
    Sign (prior i f.q) (s.bit i x y) ((m.a b).val.2.graph.edge d z) := by
  let a := m.a b
  have hp := f.lower.trans (m.lower b)
  have ho := (condition_mono hp).trans ((s.allowed (p := a) hx).2.trans (s.allowed_owner (x := x)))
  obtain ⟨u,hu,e,he⟩ := s.slot ho
  have ha := hu.trans hp
  let t := insert u _ ((m.marked b).1.1 d u ha)
  let r := prior i t
  have hr := (m.marked b).1.2 i x y d z hx hy e d u ha he
    (s.allowed (p := a) hx).1 ((s.allowed (p := a) hy).1.trans hz) r rfl
  let v := insert u _ (lower_prep a.property.2 ha)
  have hvr : prior i v ≤ r :=
    ⟨le_rfl,Gates.cut_mono _ ⟨⟨fun _ h => h.1,fun _ h _ k =>
      ⟨fun e => ⟨h.2,k.2,e⟩,fun e => e.2.2⟩⟩,fun _ h => h.1⟩⟩
  have hv : prior i v ≤ prior i a := ⟨ha,le_rfl⟩
  have hs : Sign (prior i a) (s.bit i x y) (a.val.2.graph.edge d z) :=
    signed_prefix s.real a (m.marked b).2.1 hx hy
  have hsign : Sign r (s.bit i x y) (a.val.2.graph.edge d z) :=
    prior_sign hvr ⟨fun hf => (condition_mono hv).trans (hs.1 hf),
      fun hf => (condition_mono hv).trans (hs.2 hf)⟩ hr
  let w := insert u _ (lower_prep f.q.property.2 hu)
  have hw : prior i w ≤ r := by
    have ht : earlier a.val.2 d ≤ t.val.2 :=
      ⟨le_rfl,fun _ h => ⟨h.1,vertical_lt (F := s.real) (a := u) (r := a.val.2) (d := d) h⟩⟩
    exact ⟨le_rfl,Gates.cut_mono _ ((f.past.extends b).trans ht)⟩
  exact prior_sign (show prior i w ≤ prior i f.q from ⟨hu,le_rfl⟩)
    ⟨fun hf => (condition_mono hw).trans (hsign.1 hf),
     fun hf => (condition_mono hw).trans (hsign.2 hf)⟩ hd

theorem agrees (hx : (i,.image x d) ∈ m.moves) (hy : (i,.image y z) ∈ f.q.val.2.entries)
    (b : Bool) (hb : d ∈ (m.a b).val.2.graph.vertices) (hz : z ∈ (m.a b).val.2.graph.vertices) :
    Sign (prior i f.q) (s.bit i x y) ((m.a b).val.2.graph.edge d z) := by
  have hm := f.old_move (mem_image_of_mem _ hx) (m.cover b hz) hy
  obtain ⟨c,hc⟩ := (m.side _).mp hx
  obtain ⟨k,hk⟩ := (m.side _).mp hm
  have hs : z < d := f.below.2 _ (f.below.1 _ hy)
  by_cases hi : i ∈ Prod.fst '' (m.a b).val.2.entries
  · exact f.side_sign b (on_side b hi hb hx) (on_side b hi hz hm) hs (f.decides hx hy)
  have hcb : c ≠ b := fun e => hi ⟨_,e ▸ hc,rfl⟩
  have hkb : k ≠ b := fun e => hi ⟨_,e ▸ hk,rfl⟩
  have e : k = c := (show ∀ a b c : Bool, a ≠ b → c ≠ b → a = c by decide) k b c hkb hcb
  subst k
  rw [m.agree b c _ _ hb hz ((m.marked c).2.1 _ hc) ((m.marked c).2.1 _ hk)]
  exact f.side_sign c hc hk hs (f.decides hx hy)

theorem overlap {x' y' : V} (hx : (i,.image x d) ∈ m.moves)
    (hy : (i,.image y z) ∈ f.q.val.2.entries) (hx' : (j,.image x' d) ∈ m.moves)
    (hy' : (j,.image y' z) ∈ f.q.val.2.entries) (hne : i ≠ j) :
    ∃ b, d ∈ (m.a b).val.2.graph.vertices ∧ z ∈ (m.a b).val.2.graph.vertices := by
  have hown : condition f.q.val.1 ≤ s.owner i z ⊓ s.owner j z :=
    le_inf ((s.allowed (p := f.q) hy).2.trans (s.allowed_owner (x := y)))
      ((s.allowed (p := f.q) hy').2.trans (s.allowed_owner (x := y')))
  have hz : z ∈ m.points := by
    by_contra hn
    exact incompatible_decided_signs _ _ hown ((condition_mono f.lower).trans
      (m.separate i (mem_image_of_mem _ hx) j (mem_image_of_mem _ hx') hne z hn))
  obtain ⟨b,hb⟩ := (m.side _).mp hx
  obtain ⟨c,hc⟩ := (m.side _).mp hx'
  obtain ⟨k,hk⟩ := (m.side _).mp (f.old_move (mem_image_of_mem _ hx) hz hy)
  by_cases eq : b = c
  · subst c
    refine ⟨b,(m.marked b).2.1 _ hb,?_⟩
    by_contra hn
    exact incompatible_decided_signs _ _ hown ((condition_mono (f.lower.trans (m.lower b))).trans
      ((m.marked b).2.2.2.1 i (mem_image_of_mem _ hb) j (mem_image_of_mem _ hc) hne z hn))
  have hk' : k = b ∨ k = c := (show ∀ a b c : Bool, b ≠ c → a = b ∨ a = c by decide) k b c eq
  refine ⟨k,?_,(m.marked k).2.1 _ hk⟩
  rcases hk' with rfl|rfl
  · exact (m.marked _).2.1 _ hb
  exact (m.marked _).2.1 _ hc

end Place
end Plan
end IU1635.Gates.Script
