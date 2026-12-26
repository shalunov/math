import IU1635Steps
/-! Carry out the well-founded construction over the actual small
union of vertices and overlap marks. The case of no points is the
empty union in the very same order. -/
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

theorem assemble (h : ν.IsRegular) (sat : s.Saturate A) (hs : m.stages ⊆ A) :
    ∃ q : g.OrderAt A, q.val.1 ≤ m.p ∧ ∀ b, q.val.2 ≤ (m.a b).val.2 := by
  classical
  let I := m.points
  let b := m.a false
  let base : g.OrderAt A :=
    ⟨b.val,fun _ e => hs (mem_image_of_mem Prod.fst ((m.side _).mpr ⟨false,e⟩)),b.property.2⟩
  let step (i : I) (a : ∀ j : I, j < i → g.OrderAt A) : g.OrderAt A :=
    if he : ∃ q : g.OrderAt A, m.Through i.val q ∧ ∀ j (hj : j < i), q ≤ a j hj then
      he.choose
    else base
  let f : I → g.OrderAt A := wellFounded_lt.fix step
  have rec_eq (i : I) : f i = step i (fun j _ => f j) := wellFounded_lt.fix_eq step i
  have inv (i : I) : m.Through i.val (f i) ∧ ∀ j, j < i → f i ≤ f j := by
    induction i using (wellFounded_lt (α := I)).induction with
    | h i ih =>
      have ha : Antitone (fun j : Iio i => f j) := by
        intro j k hjk
        rcases (show j.val ≤ k.val from hjk).eq_or_lt with e|e
        · exact le_of_eq (congrArg f e.symm)
        exact (ih k.val k.property).2 _ e
      obtain ⟨r,hr,hf,ht,hb,hd⟩ := collect h ((mk_subtype_le _).trans_lt m.short)
        (fun j : Iio i => j.val.val) (fun j => f j) ha (fun j => (ih j.val j.property).1)
      have lo : Below r.val.2 i.val := by
        refine ⟨ht,?_⟩
        intro z hz
        obtain ⟨j,hj⟩ := hb z hz
        exact hj.trans_lt j.property
      have hp : m.Past r.val.2 i.val :=
        fun z hz hl => hd ⟨⟨z,hz⟩,hl⟩
      obtain ⟨q,hq,hq'⟩ := advance h sat hs r hr lo hp
      have he : ∃ q : g.OrderAt A, m.Through i.val q ∧ ∀ j, j < i → q ≤ f j :=
        ⟨q,hq',fun j hj => hq.trans (hf ⟨j,hj⟩)⟩
      rw [rec_eq]
      simp only [step,dite_eq_left he]
      exact he.choose_spec
  have ha : Antitone f := by
    intro i j hij
    rcases hij.eq_or_lt with rfl|hl
    · exact le_rfl
    exact (inv j).2 i hl
  obtain ⟨q,hq,_,_,_,hd⟩ := collect h m.short (fun i : I => i.val) f ha (fun i => (inv i).1)
  have done (z : V) (hz : z ∈ m.points) : m.Done q.val.2 z := hd ⟨z,hz⟩
  refine ⟨q,hq,?_⟩
  intro k
  refine ⟨⟨fun z hz => (done z (m.cover k hz)).1,?_⟩,?_⟩
  · intro z hz x hx
    rcases lt_trichotomy z x with hl|e|hl
    · have hh := (done x (m.cover k hx)).2.2 k hx z hz hl
      exact ⟨fun h => (m.a k).val.2.graph.symmetric (hh.mp (q.val.2.graph.symmetric h)),
        fun h => q.val.2.graph.symmetric (hh.mpr ((m.a k).val.2.graph.symmetric h))⟩
    · subst x
      exact iff_of_true (q.val.2.graph.reflexive (done z (m.cover k hz)).1)
        ((m.a k).val.2.graph.reflexive hz)
    exact (done z (m.cover k hz)).2.2 k hz x hx hl
  · intro u hu
    have h := (m.marked k).2.1 _ hu
    exact (done _ (m.cover k h)).2.1 (Or.inl ⟨(m.side _).mpr ⟨k,hu⟩,rfl⟩)

end Plan

def AmalgamateAt (A : Set T) : Prop :=
  ∀ a b : g.Full, s.Prepared a → s.Prepared b → Clean a.val.2 b.val.2 →
    (∀ u ∈ a.val.2.entries, u.1 ∈ A) → (∀ u ∈ b.val.2.entries, u.1 ∈ A) →
    ∀ p : P, p ≤ a.val.1 → p ≤ b.val.1 →
    ∃ q ≤ p, ∃ w : Data θ ν, w ≤ a.val.2 ∧ w ≤ b.val.2 ∧ g.Legal q w

theorem Saturate.amalgamate {s : Script g} (sat : s.Saturate A) (h : ν.IsRegular) :
    s.AmalgamateAt A := by
  intro a b ha hb hc sa sb p hp hp'
  obtain ⟨m,hm,h₀,h₁⟩ := s.plan h a b ha hb hc p hp hp'
  have hs : m.stages ⊆ A := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨(_|_),he⟩ := (m.side _).mp hu
    · rw [h₀] at he
      exact sa _ he
    rw [h₁] at he
    exact sb _ he
  obtain ⟨q,hq,hd⟩ := Plan.assemble h sat hs
  exact ⟨q.val.1,hq.trans hm,q.val.2,h₀ ▸ hd false,h₁ ▸ hd true,q.property.2⟩

end IU1635.Gates.Script
