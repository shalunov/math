import FaceSpaces1794

/-! Range separation converts actual ordinal arrays to families. Conversely
an enumeration onto the family is itself a covering array. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

variable {J W S O K : Obj.{u}} {I : Type (u+1)} [Nontrivial I] {X : I → Type (u+1)}
  {s : Spaces.{u}}

theorem Context.range (l : Context V C R g e k) (hj : J ∈ byNames V C g)
    (ha : a ∈ byNames V C g) (hw : W ∈ byNames V C g) (fn : SetFunction J a W) :
    ∃ S ∈ byNames V C g, S ⊆ a ∧ SetFunction J S W ∧
      ∀ y ∈ S, ∃ i ∈ J, pairSet i y ∈ W := by
  obtain ⟨S,hs,m⟩ := l.select ha hj hw hj hj _ (fun L => L.someTest 1 3 (L.edgeTest 2 3 0))
  have sub : S ⊆ a := PSet.subset_iff.mpr fun z hz => ((m _).mp hz).1
  have edge (i) (hi : i ∈ J) (y) (hy : y ∈ a) (he : pairSet i y ∈ W) : y ∈ S :=
    (m _).mpr ⟨hy,_,hi,he⟩
  refine ⟨_,hs,sub,⟨?_,?_⟩,fun y hy => ((m _).mp hy).2⟩
  · intro z hz
    obtain ⟨i,hi,y,hy,e'⟩ := fn.1 _ hz
    exact ⟨_,hi,_,edge _ hi _ hy ((PSet.Mem.congr_left e').mp hz),e'⟩
  · intro i hi
    obtain ⟨y,hy,he⟩ := (fn.2 i hi).1
    exact ⟨⟨_,edge _ hi _ hy he,he⟩,fun _ hy _ hz =>
      (fn.2 i hi).2 _ (PSet.subset_iff.mp sub hy) _ (PSet.subset_iff.mp sub hz)⟩

theorem widen (sub : S ⊆ a) (fn : SetFunction J S W) : SetFunction J a W := by
  have inc := PSet.subset_iff.mp sub
  have at' (i y) (h : pairSet i y ∈ W) : y ∈ S := by
    obtain ⟨_,_,_,hy,e'⟩ := fn.1 _ h
    exact (PSet.Mem.congr_left (groundPair_inj e').2).mpr hy
  constructor
  · intro z hz
    obtain ⟨_,hi,_,hy,e'⟩ := fn.1 _ hz
    exact ⟨_,hi,_,inc hy,e'⟩
  · intro i hi
    obtain ⟨_,hy,he⟩ := (fn.2 i hi).1
    exact ⟨⟨_,inc hy,he⟩,fun _ _ _ _ e₁ e₂ => (fn.2 i hi).2 _ (at' _ _ e₁) _
      (at' _ _ e₂) e₁ e₂⟩

theorem Context.same_length (l : Context V C R g e k)
    (h : FullSpaces (byNames V C g) O K (keys I) (keys (sites X)) (keys (TaggedFace X)) s)
    (hj : J ∈ byNames V C g) :
    s.Arrays X K (byNames V C g) J ↔ s.Families X K (byNames V C g) J := by
  constructor
  · rintro ⟨W,hw,fn,r⟩
    obtain ⟨S,hs,u,fn',sur⟩ := l.range hj h.rules hw fn
    refine ⟨_,(h.families _ hs).mpr u,_,hw,fn',sur,fun A ha => ?_⟩
    obtain ⟨_,_,D,_,e',f⟩ := r _ ha
    obtain ⟨_,_,_,hd,e⟩ := fn'.1 _ e'
    exact ⟨D,(PSet.Mem.congr_left (groundPair_inj e).2).mpr hd,f⟩
  · rintro ⟨S,hs,W,hw,fn,sur,r⟩
    have u := (h.families _ (trans_extension l.d.trans h.catalogue hs)).mp hs
    refine ⟨_,hw,widen u fn,fun A ha => ?_⟩
    obtain ⟨D,hd,f⟩ := r _ ha
    obtain ⟨_,hi,e'⟩ := sur D hd
    exact ⟨_,hi,_,PSet.subset_iff.mp u hd,e',f⟩

theorem Context.omission (l : Context V C R g e k)
    (h : FullSpaces (byNames V C g) O K (keys I) (keys (sites X)) (keys (TaggedFace X)) s)
    (hj : J ∈ byNames V C g) :
    (¬s.Families X K (byNames V C g) J) ↔
      ∀ W ∈ byNames V C g, SetFunction J s.rules W → ∃ A ∈ s.outputs, ¬s.Row X K J W A := by
  rw [← l.same_length h hj,Spaces.Arrays]
  simp only [not_exists,not_and,not_forall]
  simp only [exists_prop]

end IU1794.Extension.Internal.Ordinary.Total
end
