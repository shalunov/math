import ArrayEvaluation1794

/-! Descend each successful labeling to the actual index assignment in V. The tuple on which the decoder runs may be new as a choice, but every one of its coordinates is old. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
open IU1632
variable {I : Type (u+1)} [Nontrivial I] {X : I → Type (u+1)} {s₀ : Spaces.{u}}
variable {L A : Obj.{u}}

def CodesAt (D E g K L Z : Obj.{u}) (X : I → Type (u+1)) :=
  ∀ x ∈ keys (TaggedFace X), ∀ i ∈ K, pairSet x i ∈ Z →
    ∀ y ∈ K, pairSet x y ∈ L ↔ ReadIndex D E g i y

omit [Nontrivial I] in
theorem Ground.descend_tuple [Finite I] (d : Ground V) (hi : keys I ∈ V) (hk : K ∈ V)
    (args : ∀ t, t ∈ A ↔ SetFunction (keys I) K t)
    (f : SetFunction (keys (TaggedFace X)) K Z)
    (code : CodesAt D E g K L Z X)
    (read : ∀ i ∈ K, ∀ y ∈ K, pairSet i y ∈ F ↔ ReadIndex D E g i y)
    (h : SetFunction (keys I) K r) (x : Tuple X) (a : Matches X K L r x) :
    ∃ t ∈ A, Matches X K Z t x ∧ PushTuple (keys I) K F t r := by
  choose i h₁ u using fun j => (f.2 _ ((keys_enum _).inside (tag X x j))).1
  obtain ⟨t,_,fn,m⟩ := d.graph_of_values hi hk (keys_enum _) i h₁
  refine ⟨_,(args _).mpr fn,fun j => ⟨_,h₁ j,u j,m j⟩,?_⟩
  intro z hz b hb c hc tb rc
  obtain ⟨j,ej⟩ := ((keys_enum _).all _).mp hz
  obtain ⟨_,hy,ly,ry⟩ := a j
  have h' := (keys_enum _).inside j
  have eb := (fn.2 _ h').2 _ (h₁ j) _ hb (m j)
    ((PSet.Mem.congr_left (pairSet_congr ej (.refl _))).mp tb)
  have ec := (h.2 _ h').2 _ hy _ hc ry
    ((PSet.Mem.congr_left (pairSet_congr ej (.refl _))).mp rc)
  exact (PSet.Mem.congr_left (pairSet_congr eb ec)).mp ((read _ (h₁ j) _ hy).mpr
    ((code _ ((keys_enum _).inside _) _ (h₁ j) (u j) _ hy).mp ly))

theorem RealSize.identify {U O : Obj.{u}} (r : RealSize U O K) (tr : Trans U)
    (hs : S ∈ U) (h : FullSubsets U O S) : SetBijection U K S := by
  obtain ⟨_,hy,u,f⟩ := r
  have eq := PSet.Mem.ext fun x => Iff.intro
    (fun a => (h x (tr hy a)).mpr ((u _ (tr hy a)).mp a))
    (fun a => (u x (tr hs a)).mpr ((h _ (tr hs a)).mp a))
  simpa only [SetBijection,SetFunction,PSet.Mem.congr_right eq] using f

def PossibleRead (C K J A B W Z : Obj.{u}) (X : I → Type (u+1)) (t : Spaces.{u}) :=
  ∀ x : Tuple X, ∃ r ∈ t.args, Matches X K Z r x ∧
    ∀ b ∈ t.reals, pairSet (Raw.label (coord X x)) b ∈ A →
      ∀ y ∈ K, pairSet y b ∈ B → ∃ q ∈ C, tag3 (pairSet J r) y q ∈ W

end IU1794.Extension.Internal.Ordinary.Total
end
