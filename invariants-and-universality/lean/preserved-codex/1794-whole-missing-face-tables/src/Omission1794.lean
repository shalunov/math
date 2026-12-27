import RecoverBranch1794

/-! Strict omission against each shorter arbitrary internal decoder array for an old face weight having no ground majorant. -/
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

variable {A : Obj.{u}}

theorem Producer.miss [Finite I] (p : Producer V C R g e k)
    (s : SingularData V K M) (q : GroundPower V K Q) (cf : ∀ y ∈ M, ¬Cofinal V y K)
    (count : PartitionCount V C R K) (cont : RealSize (byNames V C g) omegaCode K)
    (ho : omegaCode ∈ K) (hi : keys I ∈ V) (ht : keys (TaggedFace X) ∈ V)
    (hx : keys (sites X) ∈ V) (he : faceEdges X ∈ V)
    (hw : W ∈ V) (w : SetFunction (keys (sites X)) M W) (unb : Undominated V M W X)
    (dom : FaceDomain (byNames V C g) omegaCode K X s₀)
    (hj : J ∈ Q) (ha : A ∈ byNames V C g) (array : SetFunction J s₀.rules A) :
    ∃ a ∈ s₀.outputs, ¬s₀.Row X K J A a := by
  have l := p.context
  have d := l.d
  have jv := d.trans q.ground hj
  have mv := d.trans s.ground s.short
  obtain ⟨_,_,c⟩ := (catalogue_iff s.ground).mp count
  obtain ⟨hu,args⟩ := d.finite_space hi s.ground (keys_enum _) p.old p.transitive
    dom.args dom.arguments
  obtain ⟨_,hv,pr⟩ := d.product jv hu
  obtain ⟨_,hb,code,_,hg,_,_,_,dec,test⟩ := p.array_decision c s.short hi ht dom cont hv pr ha array
  obtain ⟨_,_,_,book⟩ := d.book s q cf
  obtain ⟨_,hr,_,miss⟩ := l.escape_branch s q c hi (s.finite_short d ho hi (keys_enum _))
    hj hu hv pr hg dec book.codes book.graph mv
  obtain ⟨a,h,table⟩ := p.new_table s book dom hx hw w hr hb code
  refine ⟨_,h,fun row => ?_⟩
  obtain ⟨_,ij,_,hz,fn,read⟩ := test _ h row
  obtain ⟨_,ik,v⟩ := d.high_slice s hi ht hx he hw unb hz fn
  obtain ⟨_,hs,sub,sm,t⟩ := d.recover s book l.c hi hu args hr (d.trans jv ij) ik hg w fn v read table
  exact miss _ ij _ ik _ hs sub sm t

structure ExactArrays (U K Q : Obj.{u}) (X : I → Type (u+1)) (s : Spaces.{u}) : Prop where
  domain : FaceDomain U omegaCode K X s
  cover : s.Arrays X K U Q
  family : s.Families X K U Q
  strict : ∀ J ∈ Q, ¬s.Arrays X K U J
  strictFamilies : ∀ J ∈ Q, ¬s.Families X K U J
  miss : ∀ J ∈ Q, ∀ W ∈ U, SetFunction J s.rules W → ∃ a ∈ s.outputs, ¬s.Row X K J W a

theorem Producer.exact_arrays [Finite I] (p : Producer V C R g e k)
    (s : SingularData V K M) (q : GroundPower V K Q) (cf : ∀ y ∈ M, ¬Cofinal V y K)
    (count : PartitionCount V C R K) (cont : RealSize (byNames V C g) omegaCode K)
    (ho : omegaCode ∈ K) (hi : keys I ∈ V) (ht : keys (TaggedFace X) ∈ V)
    (hx : keys (sites X) ∈ V) (he : faceEdges X ∈ V)
    (small : SetAtMost V (keys (TaggedFace X)) K)
    (hw : W ∈ V) (w : SetFunction (keys (sites X)) M W) (unb : Undominated V M W X) :
    ∃ t, ExactArrays (byNames V C g) K Q X t := by
  obtain ⟨t,dom⟩ := p.face_spaces (p.context.d.trans s.ground ho) s.ground hi hx ht
  have hc := (p.preserved_power s q count).size
  obtain ⟨_,u,v⟩ := p.cover s q hc ho hi ht hx he small dom
  have m (J) (h : J ∈ Q) (A) (a : A ∈ byNames V C g) :=
    p.miss s q cf count cont ho hi ht hx he hw w unb dom h a
  have j (J) (h : J ∈ Q) := PSet.subset_iff.mp p.old (p.context.d.trans q.ground h)
  have n (J) (h : J ∈ Q) := (dom.omitted_iff J (j J h)).mpr (m _ h)
  exact ⟨_,dom,u,v,fun _ h a => n _ h ((dom.equivalent _ (j _ h)).mp a),n,m⟩

end IU1794.Extension.Internal.Ordinary.Total
end
