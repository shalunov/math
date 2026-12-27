import BranchDecision1794

/-! From a face weight with no old majorant obtain a bounded-label slice carrying cofinally many heights. The selected majorant, if needed, is a ground graph. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1632
variable {I : Type (u+1)} [Nontrivial I] {X : I → Type (u+1)} {s₀ : Spaces.{u}}

def Undominated (V M W : Obj.{u}) (X : I → Type (u+1)) :=
  ∀ h ∈ V, SetFunction (keys (TaggedFace X)) M h →
    ∃ x : Tuple X, ∃ y ∈ M, pairSet (Raw.label (coord X x)) y ∈ W ∧
      ∀ i : I, ∃ z ∈ y, pairSet (Raw.label (tag X x i)) z ∈ h

def LowAt (K Z i : Obj.{u}) (X : I → Type (u+1)) (x : Tuple X) :=
  ∀ j : I, ∃ b ∈ K, pairSet (Raw.label (tag X x j)) b ∈ Z ∧ b ∈ i

def HighSlice (K M Z W i : Obj.{u}) (X : I → Type (u+1)) :=
  ∀ r ∈ M, ∃ x : Tuple X, ∃ y ∈ M, pairSet (Raw.label (coord X x)) y ∈ W ∧
    r ∈ y ∧ LowAt K Z i X x

def WeakSite (K L T H Z b x : Obj.{u}) :=
  ∀ j ∈ L, ∃ t ∈ T, tag3 x j t ∈ H ∧ ∃ y ∈ K, pairSet t y ∈ Z ∧ (y ∈ b ∨ y.Equiv b)

def LocalBound (K M L T H Z W A t r : Obj.{u}) :=
  ∃ b ∈ K, pairSet t b ∈ Z ∧ ∀ x ∈ A, ∀ y ∈ M, pairSet x y ∈ W →
    WeakSite K L T H Z b x → r ∉ y

theorem weak_iff (x : Tuple X) : WeakSite K (keys I) (keys (TaggedFace X)) (faceEdges X)
    Z b (Raw.label (coord X x)) ↔
    ∀ j : I, ∃ y ∈ K, pairSet (Raw.label (tag X x j)) y ∈ Z ∧ (y ∈ b ∨ y.Equiv b) := by
  constructor
  · intro h j
    obtain ⟨_,_,m,_,hy,t,e'⟩ := h _ ((keys_enum _).inside j)
    exact ⟨_,hy,(PSet.Mem.congr_left (pairSet_congr ((exact_edge x j _).mp m)
      (.refl _))).mp t,e'⟩
  · intro h j hj
    obtain ⟨i,ei⟩ := ((keys_enum _).all _).mp hj
    exact ⟨_,(keys_enum _).inside (tag X x i),(PSet.Mem.congr_left
      (pairSet_congr (pairSet_congr (.refl _) ei) (.refl _))).mpr
      ((exact_edge x i _).mpr (.refl _)),h i⟩

theorem SingularData.local_bound (s : SingularData V K M)
    (fn : SetFunction (keys (TaggedFace X)) K Z)
    (bad : ¬∃ i ∈ K, HighSlice K M Z W i X) (ht : t ∈ keys (TaggedFace X)) :
    ∃ r ∈ M, LocalBound K M (keys I) (keys (TaggedFace X)) (faceEdges X) Z W (keys (sites X)) t r := by
  obtain ⟨b,hb,m⟩ := (fn.2 _ ht).1
  obtain ⟨i,hi,bi⟩ := s.up hb
  have h : ¬HighSlice K M Z W i X := fun u => bad ⟨_,hi,u⟩
  obtain ⟨r,u⟩ := not_forall.mp h
  obtain ⟨hr,v⟩ := Classical.not_imp.mp u
  refine ⟨_,hr,_,hb,m,fun z hz y hy a l ry => ?_⟩
  obtain ⟨x,ex⟩ := all_sites hz
  have t' : WeakSite K (keys I) (keys (TaggedFace X)) (faceEdges X) Z b (Raw.label (coord X x)) := by
    simpa only [WeakSite,tag3,PSet.Mem.congr_left (pairSet_congr
      (pairSet_congr ex (.refl _)) (.refl _))] using l
  refine v ⟨x,_,hy,(PSet.Mem.congr_left (pairSet_congr ex (.refl _))).mp a,ry,fun j => ?_⟩
  obtain ⟨_,hc,n,e'⟩ := (weak_iff _).mp t' j
  exact ⟨_,hc,n,e'.elim (fun h => (s.ordinal.element hi).trans bi h)
    (fun he => (PSet.Mem.congr_left he).mpr bi)⟩

end IU1794.Extension.Internal.Ordinary.Total
end
