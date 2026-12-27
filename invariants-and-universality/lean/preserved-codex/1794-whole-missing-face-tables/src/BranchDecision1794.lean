import CapturedSets1794

/-! One old branch escapes every row and every cutoff of the actual simultaneous decision matrix. -/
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
variable {A L G U : Obj.{u}}

theorem Context.escape_branch (l : Context V C R g e k)
    (s : SingularData V K M) (q : GroundPower V K Q) (c : Catalogue V C R K D E)
    (hl : L ∈ V) (small : Short V K L)
    (hj : J ∈ Q) (hA : A ∈ V) (ht : T ∈ V) (pr : Cartesian J A T)
    (hu : t ∈ V) (dec : Decision T K g t f k)
    (hz : Z ∈ V) (hg : G ∈ V) (ha : a ∈ V) :
    ∃ x ∈ V, x ⊆ K ∧ ∀ j ∈ J, ∀ i ∈ K, ∀ S ∈ V, S ⊆ K →
      (∀ y ∈ S, BoxImage C L A j i t y) → ¬UnionCode K Z G a S x := by
  have d := l.d
  have jv := d.trans q.ground hj
  obtain ⟨U,hU,pow,bij⟩ := q.subsets
  obtain ⟨b,hb,m⟩ := d.product jv s.ground
  have sh := s.times_k q d jv (show Short V Q J from ⟨_,hj,d.self_le jv⟩) hb m
  obtain ⟨F,hf,r⟩ := d.capture_graph l.c hl hA jv s.ground hz hg ha hU hu hb
  have rows (z) (h : z ∈ b) : ∃ Y ∈ V, SliceOf U F z Y ∧ Short V K Y := by
    obtain ⟨_,hj',_,hi,u⟩ := (m _).mp h
    obtain ⟨_,hw,w,e'⟩ := l.small_image s c hl small hi jv hj' hA ht pr hu dec
    exact d.capture_small s hz hg ha hU pow hf jv hj' hi u (r _ h) hw w e'
  obtain ⟨_,hx,miss⟩ := d.omit_slice s q hU bij hb sh hf rows
  have xv := d.trans hU hx
  refine ⟨_,xv,(pow _ xv).mp hx,fun _ h _ v _ t b w cod => ?_⟩
  have z := (m _).mpr ⟨_,h,_,v,.refl _⟩
  exact miss _ z ((r _ z _ hx).mpr ⟨_,h,_,v,.refl _,_,(pow _ t).mpr b,w,cod⟩)

end IU1794.Extension.Internal.Ordinary.Total
end
