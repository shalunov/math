import IU231ProductMaps

/-! Least-Supports.tex 514–530 and 559–571. The same comparisons of
three independent arguments will be justified under each reading. -/
open Set Function Filter
open InvariantsUniversality.PrimeExtension
open scoped Classical
namespace InvariantsUniversality.Resampling
noncomputable section

variable {X : ℕ → Type*} {Y : Type*}

def E (I : BitIdeal ℕ) (x y : Bank X) : Prop := {i | x i ≠ y i} ∈ I.sets

def Observes (I : BitIdeal ℕ) (f : Bank X → Y) (F : Y → Y → Prop) : Prop :=
  ∀ x y, E I x y → F (f x) (f y)

def event (f : Bank X → Y) (F : Y → Y → Prop) (a : Set ℕ) : Set (Pair X) :=
  {p | F (f p.1) (f (splice a p.1 p.2))}

def J (L : Filter (Pair X)) (f : Bank X → Y) (F : Y → Y → Prop) : Set (Set ℕ) :=
  {a | event f F a ∈ L}

def OneClass (l : Filter (Bank X)) (f : Bank X → Y) (F : Y → Y → Prop) : Prop :=
  ∃ y : Y, ∀ᶠ x in l, F y (f x)

theorem source_subset {I : BitIdeal ℕ} {f : Bank X → Y} {F : Y → Y → Prop}
    (obs : Observes I f F) (L : Filter (Pair X)) : I.sets ⊆ J L f F := by
  intro a ha
  apply Eventually.of_forall
  intro p
  apply obs
  apply I.mono_mem _ ha
  intro i hi
  by_contra h
  exact hi (by simp [splice,h])

/-- Downward closure uses two comparisons to the same fresh z.
The last splice overrides any overlap in the union calculation. -/
def testIdeal (L : Filter (Pair X)) (T : Filter (Triple X))
    (f : Bank X → Y) (F : Y → Y → Prop) (hF : Equivalence F)
    (xy : Tendsto Prod.fst T L)
    (left : ∀ a, Tendsto (leftPair a) T L)
    (reflectXY : ∀ a, Prod.fst ⁻¹' event f F a ∈ T → event f F a ∈ L)
    (reflectRight : ∀ a b, rightPair b ⁻¹' event f F a ∈ T → event f F a ∈ L) :
    BitIdeal ℕ where
  sets := J L f F
  empty_mem := by
    apply Eventually.of_forall
    intro p
    change F (f p.1) (f (splice ∅ p.1 p.2))
    rw [splice_empty]
    exact hF.refl _
  mono_mem := by
    intro b a sub ha
    apply reflectXY b
    have h : event f F a ∈ L := ha
    have xz : leftPair ∅ ⁻¹' event f F a ∈ T := left ∅ h
    have yz : leftPair b ⁻¹' event f F a ∈ T := left b h
    filter_upwards [xz,yz] with t ht hu
    change F (f (splice ∅ t.1.1 t.1.2)) (f (splice a (splice ∅ t.1.1 t.1.2) t.2)) at ht
    change F (f (splice b t.1.1 t.1.2)) (f (splice a (splice b t.1.1 t.1.2) t.2)) at hu
    rw [splice_empty] at ht
    rw [common_fresh sub] at hu
    exact hF.trans ht (hF.symm hu)
  union_mem := by
    intro a b ha hb
    apply reflectRight (a ∪ b) b
    have h : Prod.fst ⁻¹' event f F a ∈ T := xy (show event f F a ∈ L from ha)
    have k : leftPair a ⁻¹' event f F b ∈ T := left a (show event f F b ∈ L from hb)
    filter_upwards [h,k] with t ht hu
    change F (f (splice a t.1.1 t.1.2)) (f (splice b (splice a t.1.1 t.1.2) t.2)) at hu
    rw [successive] at hu
    exact hF.trans ht hu

theorem all_iff_one_class (L : Filter (Pair X)) (l : Filter (Bank X))
    (f : Bank X → Y) (F : Y → Y → Prop) (hF : Equivalence F)
    (K : BitIdeal ℕ) (eq : K.sets = J L f F)
    (first : Tendsto Prod.fst L l) (second : Tendsto Prod.snd L l)
    (sectionFull : ∀ S ∈ L, ∃ x, ∀ᶠ y in l, (x,y) ∈ S) :
    K.sets = univ ↔ OneClass l f F := by
  constructor
  · intro all
    have hu : event f F univ ∈ L := show univ ∈ J L f F by rw [← eq,all]; trivial
    obtain ⟨x,hx⟩ := sectionFull _ hu
    refine ⟨f x, hx.mono ?_⟩
    intro y hy
    change F (f x) (f (splice univ x y)) at hy
    rwa [splice_univ] at hy
  · rintro ⟨y,hy⟩
    have hu : event f F univ ∈ L := by
      filter_upwards [first.eventually hy,second.eventually hy] with p hp hq
      change F (f p.1) (f (splice univ p.1 p.2))
      rw [splice_univ]
      exact hF.trans (hF.symm hp) hq
    have hall : univ ∈ K.sets := eq.symm ▸ (show univ ∈ J L f F from hu)
    exact eq_univ_of_forall (fun a => K.mono_mem (subset_univ a) hall)

theorem finite_invariance {I : BitIdeal ℕ} (fin : I.ContainsFinite)
    {f : Bank X → Y} {F : Y → Y → Prop} (obs : Observes I f F) (hF : Equivalence F)
    (a : Set ℕ) (p q : Pair X) (h : {i | (p.1 i,p.2 i) ≠ (q.1 i,q.2 i)}.Finite) :
    (p ∈ event f F a ↔ q ∈ event f F a) := by
  have hx := obs p.1 q.1 (fin _ (h.subset (fun _ hi e => hi (congrArg Prod.fst e))))
  have hs : F (f (splice a p.1 p.2)) (f (splice a q.1 q.2)) := by
    apply obs
    apply fin
    apply h.subset
    intro i hi e
    exact hi (by unfold splice; rw [show p.1 i = q.1 i from congrArg Prod.fst e,
      show p.2 i = q.2 i from congrArg Prod.snd e])
  exact ⟨fun h => hF.trans (hF.symm hx) (hF.trans h hs),
    fun h => hF.trans hx (hF.trans h (hF.symm hs))⟩

end
#print axioms source_subset
#print axioms testIdeal
#print axioms all_iff_one_class
#print axioms finite_invariance
end InvariantsUniversality.Resampling
