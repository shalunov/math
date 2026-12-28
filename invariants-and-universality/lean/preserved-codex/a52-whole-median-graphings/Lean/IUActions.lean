import IUFolner
import IUCharts
/-!
The oriented-edge proposition and the input from an action. For the
action use all available labels in a symmetrized finite set. This also
covers edges for which several translations agree.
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
variable [StandardBorelSpace X]

variable {Γ : Type*} [Group Γ]

def ink (ℓ : Tip G → Γ) (s : Γ) (x y : X) : Prop :=
  ∃ e : G.Adj x y, ℓ ⟨(x,y),e⟩ = s

/-- Measurability on the space of edges, with a countable discrete target,
is equivalently the Borelness of each fiber. -/
def Labeled (G : SimpleGraph X) (Γ : Type*) [Group Γ] : Prop :=
  ∃ (S : Finset Γ) (ℓ : Tip G → Γ), (∀ t, ℓ t ∈ S) ∧
    (∀ s, MeasurableSet {t | ℓ t = s}) ∧
    (∀ x y (e : G.Adj x y), ℓ ⟨(y,x),e.symm⟩ = (ℓ ⟨(x,y),e⟩)⁻¹) ∧
    (∀ x y, Travel (ink ℓ) x y 1 → x = y)

omit [StandardBorelSpace X] in
theorem Labeled.coding (a : BorelRel G.Adj) (h : Labeled G Γ) :
    Nonempty (Coding G Γ) := by
  obtain ⟨S,ℓ,sm,mb,rv,law⟩ := h
  refine ⟨⟨S,ink ℓ,?_,?_,?_,?_,law⟩⟩
  · exact fun x y => ⟨fun e => ⟨_,e,rfl⟩,fun ⟨_,e,_⟩ => e⟩
  · rintro s x y ⟨e,rfl⟩
    exact sm _
  · rintro s x y ⟨e,rfl⟩
    exact ⟨e.symm,rv _ _ e⟩
  · intro s
    have em : MeasurableEmbedding (fun t : Tip G => t.val) :=
      MeasurableEmbedding.subtype_coe a
    have eq : {p : X × X | ink ℓ s p.1 p.2} = Subtype.val '' {t | ℓ t = s} := by
      ext ⟨x,y⟩
      constructor
      · rintro ⟨e,he⟩
        exact ⟨⟨(x,y),e⟩,he,rfl⟩
      · rintro ⟨⟨⟨u,v⟩,e⟩,t,h⟩
        change (u,v) = (x,y) at h
        cases h
        exact ⟨e,t⟩
    change MeasurableSet {p : X × X | ink ℓ s p.1 p.2}
    rw [eq]
    exact em.measurableSet_image' (mb s)

theorem finite_labels [Countable Γ] (a : Amenable Γ) (b : BorelRel G.Adj)
    (lab : Labeled G Γ) : DegreeBound G ∧ UAmenable G := by
  obtain ⟨A⟩ := lab.coding b
  exact ⟨A.degree,A.uamenable a⟩

theorem edge_labels [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (a : Amenable Γ) (b : BorelRel G.Adj)
    (S : Finset Γ) (ℓ : Tip G → Γ) (m : Measurable ℓ) (sm : ∀ t, ℓ t ∈ S)
    (rv : ∀ x y (e : G.Adj x y), ℓ ⟨(y,x),e.symm⟩ = (ℓ ⟨(x,y),e⟩)⁻¹)
    (law : ∀ x y, Travel (ink ℓ) x y 1 → x = y) :
    DegreeBound G ∧ UAmenable G :=
  finite_labels a b ⟨S,ℓ,sm,fun s => m (measurableSet_singleton s),rv,law⟩

variable [MulAction Γ X]

def Translates (Γ : Type*) [Group Γ] [MulAction Γ X] (G : SimpleGraph X) : Prop :=
  ∃ S : Finset Γ, ∀ x y, G.Adj x y → ∃ g ∈ S, g • x = y

theorem Translates.coding (act : BorelAction Γ X) (a : BorelRel G.Adj)
    (h : Translates Γ G) : Nonempty (Coding G Γ) := by
  obtain ⟨S,hs⟩ := h
  let U := S ∪ S.image (·⁻¹)
  let edge (s : Γ) (x y : X) := G.Adj x y ∧ s ∈ U ∧ s • x = y
  have inv {s : Γ} (t : s ∈ U) : s⁻¹ ∈ U := by
    rcases mem_union.mp t with e|e
    · exact mem_union_right _ (mem_image_of_mem (fun s : Γ => s⁻¹) e)
    · obtain ⟨g,hg,rfl⟩ := mem_image.mp e
      rw [inv_inv]
      exact mem_union_left _ hg
  have endpoint {x y : X} {g : Γ} (p : Travel edge x y g) : g • x = y := by
    induction p with
    | nil => exact one_smul _ _
    | add _ t ih => rw [mul_smul,ih,t.2.2]
  refine ⟨⟨U,edge,?_,fun _ _ _ h => h.2.1,?_,?_,?_⟩⟩
  · intro x y
    constructor
    · intro e
      obtain ⟨s,hs',q⟩ := hs x y e
      exact ⟨s,e,mem_union_left _ hs',q⟩
    · exact fun ⟨_,e,_,_⟩ => e
  · rintro s x y ⟨e,t,rfl⟩
    exact ⟨e.symm,inv t,inv_smul_smul _ _⟩
  · exact fun s => Borel.and a ((borel_const (s ∈ U)).and
      (borel_equal.pull ((act s).comp measurable_fst) measurable_snd))
  · intro x y e
    simpa using endpoint e

theorem finite_translates [Countable Γ] (act : BorelAction Γ X) (am : Amenable Γ)
    (a : BorelRel G.Adj) (h : Translates Γ G) : DegreeBound G ∧ UAmenable G := by
  obtain ⟨A⟩ := h.coding act a
  exact ⟨A.degree,A.uamenable am⟩

end IUMedian
