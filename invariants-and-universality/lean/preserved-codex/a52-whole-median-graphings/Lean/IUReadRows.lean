import IUFiniteMedian

/-!
Literal component rows and closed balls of real radius. All quantifiers
are pointwise. In particular, both probability and variation here really
are sums on a component, and the Borel domain is connectedness itself.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
open Weiss MeasureTheory
open scoped ENat
variable [MeasurableSpace X]

abbrev ConnectedPairs (G : SimpleGraph X) :=
  {p : X × X // G.Reachable p.1 p.2}
abbrev ComponentAt (G : SimpleGraph X) (x : X) := {z // G.Reachable x z}
abbrev Family (G : SimpleGraph X) := ConnectedPairs G → ℝ

def Closed (G : SimpleGraph X) (r : ℝ) (x y : X) : Prop :=
  G.Reachable x y ∧ (G.dist x y : ℝ) ≤ r

omit [MeasurableSpace X] in
theorem closed_nat {r : ℕ} {x y : X} :
    Closed G (r : ℝ) x y ↔ Near G r x y := by
  constructor
  · rintro ⟨h,e⟩
    rw [Near,← h.coe_dist_eq_edist,Nat.cast_le]
    exact_mod_cast e
  · intro h
    have e := near_reach h
    rw [Near,← e.coe_dist_eq_edist,Nat.cast_le] at h
    exact ⟨e,Nat.cast_le.mpr h⟩

omit [MeasurableSpace X] in
theorem closed_ceil {r : ℝ} {x y : X} (h : Closed G r x y) :
    Near G ⌈r⌉₊ x y :=
  closed_nat.mp ⟨h.1,h.2.trans (Nat.le_ceil r)⟩

def totalize (μ : Family G) (x z : X) : ℝ :=
  if e : G.Reachable x z then μ ⟨(x,z),e⟩ else 0

def onPairs (G : SimpleGraph X) (p : X → X → ℝ) : Family G :=
  fun t => p t.val.1 t.val.2

structure ComponentLaw (G : SimpleGraph X) (R ε : ℝ) (μ : Family G) : Prop where
  joint : Measurable μ
  pos : ∀ t, 0 ≤ μ t
  prob : ∀ x, HasSum (fun z : ComponentAt G x => μ ⟨(x,z.val),z.property⟩) 1
  close : ∀ x y, ∀ h : Closed G R x y,
    (∑' z : ComponentAt G x,
      |μ ⟨(x,z.val),z.property⟩ - μ ⟨(y,z.val),h.1.symm.trans z.property⟩|) ≤ ε

def ComponentAmenable (G : SimpleGraph X) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∃ μ, ComponentLaw G R ε μ

def ComponentUniform (G : SimpleGraph X) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∃ (μ : Family G) (T : ℕ), ComponentLaw G R ε μ ∧
    ∀ t, μ t ≠ 0 → Closed G T t.val.1 t.val.2

omit [MeasurableSpace X] in
theorem totalize_on (μ : Family G) {x z : X} (e : G.Reachable x z) :
    totalize μ x z = μ ⟨(x,z),e⟩ := dite_eq_left e

omit [MeasurableSpace X] in
theorem totalize_off (μ : Family G) {x z : X} (e : ¬ G.Reachable x z) :
    totalize μ x z = 0 := dite_eq_right e

omit [MeasurableSpace X] in
theorem totalize_support (μ : Family G) (x : X) :
    Function.support (totalize μ x) ⊆ {z | G.Reachable x z} :=
  fun _ h => by_contra fun e => h (totalize_off μ e)

omit [MeasurableSpace X] in
theorem totalize_l1 (μ : Family G) {x y : X} (e : G.Reachable x y) :
    l1 (totalize μ x) (totalize μ y) =
    ∑' z : ComponentAt G x,
      |μ ⟨(x,z.val),z.property⟩ - μ ⟨(y,z.val),e.symm.trans z.property⟩| := by
  let f (z : X) := |totalize μ x z - totalize μ y z|
  have sub : Function.support f ⊆ {z | G.Reachable x z} := by
    intro z hz
    by_contra k
    have k' : ¬ G.Reachable y z := fun a => k (e.trans a)
    exact hz (by simp [f,totalize_off μ k,totalize_off μ k'])
  refine (tsum_subtype_eq_of_support_subset sub).symm.trans ?_
  exact tsum_congr fun z => by
    unfold f
    rw [totalize_on μ z.property,totalize_on μ (e.symm.trans z.property)]

variable {r : ℕ} {R ε : ℝ} {μ : Family G} {p : X → X → ℝ}

theorem Law.restrict (a : Law G r ε p) (h : R ≤ (r : ℝ)) :
    ComponentLaw G R ε (onPairs G p) := by
  have e : totalize (onPairs G p) = p := by
    funext x z
    by_cases hz : G.Reachable x z
    · exact totalize_on _ hz
    · exact (totalize_off _ hz).trans (a.supported x z hz).symm
  refine ⟨a.joint.comp measurable_subtype_coe,fun _ => a.pos _ _,?_,?_⟩
  · intro x
    have sub := totalize_support (onPairs G p) x
    rw [e] at sub
    exact (hasSum_subtype_iff_of_support_subset sub).mpr (a.prob x)
  · intro x y k
    rw [← totalize_l1 _ k.1,e]
    exact a.close x y (closed_nat.mp ⟨k.1,k.2.trans h⟩)

variable [StandardBorelSpace X]

theorem ComponentLaw.extend (B : BG G) (h : ComponentLaw G r ε μ) :
    Law G r ε (totalize μ) := by
  refine ⟨?_,?_,fun _ _ t => totalize_off μ t,?_,?_⟩
  · have e : MeasurableSet {p : X × X | G.Reachable p.1 p.2} := B.reach
    exact Measurable.dite h.joint (measurable_const (a:=(0:ℝ))) e
  · intro x z
    by_cases t : G.Reachable x z
    · rw [totalize_on _ t]
      exact h.pos _
    · exact (totalize_off _ t).ge
  · intro x
    apply (hasSum_subtype_iff_of_support_subset (totalize_support μ x)).mp
    have eq : totalize μ x ∘ (Subtype.val : ComponentAt G x → X) =
        (fun z => μ ⟨(x,z.val),z.property⟩) := funext fun z => totalize_on μ z.property
    exact (congrArg (fun f : ComponentAt G x → ℝ => HasSum f 1) eq).mpr (h.prob x)
  · intro x y t
    rw [totalize_l1 _ (near_reach t)]
    exact h.close x y (closed_nat.mpr t)

theorem components_iff (B : BG G) : ComponentAmenable G ↔ UAmenable G := by
  constructor
  · intro h r ε e
    obtain ⟨μ,l⟩ := h r ε e
    exact ⟨_,l.extend B⟩
  · intro h R ε e
    obtain ⟨p,a⟩ := h ⌈R⌉₊ ε e
    exact ⟨_,a.restrict (Nat.le_ceil R)⟩

omit [StandardBorelSpace X] in
theorem UniformRows.components (h : UniformRows G) : ComponentUniform G := by
  intro R ε e
  obtain ⟨p,T,a,off⟩ := h ⌈R⌉₊ ε e
  exact ⟨_,T,a.restrict (Nat.le_ceil R),fun t ht =>
    closed_nat.mpr (by_contra fun k => ht (off _ _ k))⟩

end IUMedian
