import IUGeodesic
/-!
Intrinsic halfspaces, oriented edge codes, and counting separating walls.
The set of sides is a subtype of a power set. It is used inside a single
component only, and will never be given an extrinsic Borel quotient.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
variable {C : G.ConnectedComponent}

def IsSide (A : Set (V C)) : Prop :=
  A.Nonempty ∧ Aᶜ.Nonempty ∧ Conv A ∧ Conv Aᶜ

abbrev H (C : G.ConnectedComponent) := {A : Set (V C) // IsSide A}

def bar (h : H C) : H C := ⟨h.valᶜ, h.property.2.1, by simpa using h.property.1,
  h.property.2.2.2, by simpa using h.property.2.2.1⟩

@[simp] theorem bar_mem {x : V C} {h : H C} : x ∈ (bar h).val ↔ x ∉ h.val := Iff.rfl

@[simp] theorem bar_bar (h : H C) : bar (bar h) = h :=
  Subtype.ext (compl_compl _)

theorem from_edge {a b : V C} (h : H C) (ha : a ∈ h.val)
    (hb : b ∉ h.val) (z : V C) (hz : Bt z a b) : z ∈ h.val :=
  by_contradiction fun hn => (h.property.2.2.2 hn hb hz) ha

variable (M : Median G)

def medianOp (x y z : V C) : V C := (M C x y z).choose

theorem majority (h : H C) : Stable (medianOp M) h.val := by
  intro x y z p
  have t : MedianAt x y z (medianOp M x y z) := (M C x y z).choose_spec.1
  apply p.elim
  · exact fun e => h.property.2.2.1 e.1 e.2 t.1
  · exact fun q => q.elim (fun e => h.property.2.2.1 e.1 e.2 t.2.1)
      (fun e => h.property.2.2.1 e.1 e.2 t.2.2)

include M

theorem left_side {a b : V C} (e : d a b = 1) : IsSide (front a b) := by
  have he : d b a = 1 := (sym b a).trans e
  unfold IsSide
  rw [opp_front M e]
  exact ⟨⟨a,show d a a < d a b by simp [e]⟩,
    ⟨b,show d b b < d b a by simp [he]⟩, front_conv M e, front_conv M he⟩

theorem edge_code {a b : V C} (e : d a b = 1) (h : H C) (ha : a ∈ h.val)
    (hb : b ∉ h.val) : h.val = front a b := by
  ext z
  rw [front_iff M e]
  refine ⟨fun hz => ?_,from_edge h ha hb z⟩
  rcases edge_split M e z with t|t
  · exact t
  · exact (hb (h.property.2.2.1 hz ha t)).elim

omit M in
theorem last_before {x y : V C} (h : H C) (hx : x ∈ h.val) (hy : y ∉ h.val) :
    ∃ a b, d a b = 1 ∧ a ∈ h.val ∧ b ∉ h.val := by
  by_cases he : x = y
  · exact (hy (he ▸ hx)).elim
  obtain ⟨z,hz,hd⟩ := d_step he
  by_cases ht : z ∈ h.val
  · exact last_before h ht hy
  · exact ⟨x,z,hz,hx,ht⟩
termination_by d x y
decreasing_by omega

theorem code (h : H C) : ∃ a b, d a b = 1 ∧ h.val = front a b := by
  obtain ⟨x,hx⟩ := h.property.1
  obtain ⟨y,hy⟩ := h.property.2.1
  obtain ⟨a,b,e,ha,hb⟩ := last_before h hx hy
  exact ⟨a,b,e,edge_code M e h ha hb⟩

theorem cut_exists (x y : V C) :
    ∃ F : Finset (H C), (∀ h, h ∈ F ↔ x ∈ h.val ∧ y ∉ h.val) ∧ F.card = d x y := by
  by_cases he : x = y
  · subst y
    exact ⟨∅, by simp, by simp⟩
  obtain ⟨z,hz,hd⟩ := d_step he
  have hb : Bt x z y := by unfold Bt; omega
  let k : H C := ⟨front x z,left_side M hz⟩
  have hxk : x ∈ k.val := show d x x < d x z by simp [hz]
  have hzk : z ∉ k.val := show ¬ d z x < d z z by simp
  have hyk : y ∉ k.val := fun hy => hzk (k.property.2.2.1 hxk hy hb)
  obtain ⟨F,hF,hc⟩ := cut_exists z y
  have hk : k ∉ F := fun hu => hzk ((hF k).mp hu).1
  refine ⟨insert k F, ?_, by rw [card_insert_of_notMem hk,hc,hd]⟩
  intro h
  rw [mem_insert,hF]
  constructor
  · rintro (rfl|⟨hzh,hyh⟩)
    · exact ⟨hxk,hyk⟩
    · exact ⟨by_contradiction fun hn => (h.property.2.2.2 hn hyh hb) hzh, hyh⟩
  · rintro ⟨hxh,hyh⟩
    by_cases hzh : z ∈ h.val
    · exact .inr ⟨hzh,hyh⟩
    · exact .inl (Subtype.ext (edge_code M hz h hxh hzh))
termination_by d x y
decreasing_by omega

def cuts (x y : V C) : Finset (H C) := (cut_exists M x y).choose

@[simp] theorem cut_iff {x y : V C} {h : H C} :
    h ∈ cuts M x y ↔ x ∈ h.val ∧ y ∉ h.val :=
  (cut_exists M x y).choose_spec.1 h

@[simp] theorem cut_card (x y : V C) : (cuts M x y).card = d x y :=
  (cut_exists M x y).choose_spec.2

end IUMedian

