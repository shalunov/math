import Ground1631
import MissingColorsExact

/-! The tagged deletion maps of §17.9.4, and the interface used by §17.9.5. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794
open Cardinal IU1631 InvariantsUniversality.MissingColors
universe u
variable {I : Type u}

abbrev Tuple (X : I → Type u) := (i : I) → X i
abbrev Face (X : I → Type u) (i : I) := (j : {j : I // j ≠ i}) → X j.val
def dropFace (X : I → Type u) (i : I) (x : Tuple X) : Face X i := fun j => x j.val
abbrev TaggedFace (X : I → Type u) := (i : I) × Face X i
def tag (X : I → Type u) (x : Tuple X) (i : I) : TaggedFace X := ⟨i, dropFace X i x⟩

theorem shared_face {X : I → Type u} {x y : Tuple X} {i j : I} (hxy : x ≠ y)
    (hi : dropFace X i x = dropFace X i y) (hj : dropFace X j x = dropFace X j y) :
    i = j := by
  by_contra h
  apply hxy
  funext k
  by_cases e : k = i
  · subst k
    exact congrFun hj ⟨i, h⟩
  · exact congrFun hi ⟨k, e⟩

theorem tag_injective {X : I → Type u} (x : Tuple X) : Function.Injective (tag X x) :=
  fun _ _ h => congrArg Sigma.fst h

theorem joint [Nontrivial I] (X : I → Type u) : JointlySeparate (dropFace X) := by
  intro x y h
  obtain ⟨i,j,ne⟩ := exists_pair_ne I
  by_contra hn
  exact ne (shared_face hn (congrFun h i) (congrFun h j))

/-- One independent function on each deleted-coordinate domain. The key
of the projection system is literally a tagged face. -/
def faceSystem [Nonempty I] (X : I → Type u) : IU1631.System.{u} where
  decoder := PUnit.{u+1}
  label := I
  site _ := Tuple X
  domain := Face X
  slot _ := I
  used _ := inferInstance
  owner _ i := i
  project _ := dropFace X

theorem key_eq [Nonempty I] (X : I → Type u) (x : Tuple X) (i : I) :
    (faceSystem X).key ⟨PUnit.unit,x⟩ i = tag X x i := rfl

def ReadsFaces (X : I → Type u) (κ : Cardinal.{u}) {R : Type u}
    (D : (I → Color κ) → R) (A : Tuple X → R) : Prop :=
  ∃ f : TaggedFace X → Color κ, ∀ x, D (fun i => f (tag X x i)) = A x

theorem reads_iff {X : I → Type u} {κ : Cardinal.{u}}
    {D : (I → Color κ) → Color κ} {A : Tuple X → Color κ} :
    ReadsFaces X κ D A ↔ Reads (dropFace X) D A := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨fun i z => f ⟨i,z⟩,h⟩
  · rintro ⟨f,h⟩
    exact ⟨fun z => f z.1 z.2,h⟩

theorem cover_iff [Nonempty I] (X : I → Type u) {κ : Cardinal.{u}} {J : Type u}
    (D : J → (I → Color κ) → Color κ) :
    IU1631.System.covers (S := faceSystem X) (κ := κ) (fun j _ => D j) ↔
      Covers (dropFace X) D := by
  constructor
  · intro h a
    obtain ⟨j,f,hf⟩ := h (fun z => a z.2)
    exact ⟨j,reads_iff.mp ⟨f,fun x => (hf ⟨PUnit.unit,x⟩).symm⟩⟩
  · intro h a
    obtain ⟨j,hj⟩ := h (fun x => a ⟨PUnit.unit,x⟩)
    obtain ⟨f,hf⟩ := reads_iff.mpr hj
    refine ⟨j,f,?_⟩
    rintro ⟨⟨⟩,x⟩
    exact (hf x).symm

end IU1794
end
#print axioms IU1794.shared_face
#print axioms IU1794.joint
#print axioms IU1794.cover_iff
