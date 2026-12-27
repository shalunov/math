import PartitionLaw1794

/-! Transfer from the actual old cardinal of the zero-allowing families on any dense order presentation and in particular the positive part of a complete Boolean algebra. -/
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
variable {I : Type (u+1)} {v : I → Obj.{u}}
variable {Θ : Obj.{u}}

theorem presented_faces_17_9_4 (d : Ground V) (coll : Collection V)
    (hc : C ∈ V) (hr : R ∈ V) (o : OrderCode C R k) (gen : SetGeneric V C R g)
    (r : Reflects e) (den : DenseImages e) (a : Enumeration K v)
    (s : SingularData V K M) (q : GroundPower V K Q) (cf : ∀ y ∈ M, ¬Cofinal V y K)
    (un : omegaCode ∈ M) (b : BethOmega V M Θ) (count : OldPartitionCount e k v V C K)
    (cont : RealSize (byNames V C g) omegaCode K) :
    FaceConclusion V C R g K Q Θ := by
  have l : Context V C R g e k := ⟨d,hc,hr,o,r,gen⟩
  exact (l.producer coll den).face_result s q cf un b ((l.old_partitions den a).mp count) cont

theorem boolean_faces_17_9_4 {key : Positive B → Obj.{u}} (d : Ground V) (coll : Collection V)
    (hc : C ∈ V) (hr : R ∈ V) (o : OrderCode C R key) (gen : SetGeneric V C R g)
    (a : Enumeration K v) (s : SingularData V K M) (q : GroundPower V K Q)
    (cf : ∀ y ∈ M, ¬Cofinal V y K) (un : omegaCode ∈ M) (b : BethOmega V M Θ)
    (count : OldPartitionCount (positive B) key v V C K)
    (cont : RealSize (byNames V C g) omegaCode K) :
    FaceConclusion V C R g K Q Θ :=
  presented_faces_17_9_4 d coll hc hr o gen positive_reflects densePositive a
    s q cf un b count cont

end IU1794.Extension.Internal.Ordinary.Total
end
