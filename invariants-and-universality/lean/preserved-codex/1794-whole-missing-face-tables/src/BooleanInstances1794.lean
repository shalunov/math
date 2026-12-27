import CohenInstances1794

/-! Ground-coded Boolean partitions and the continuum guard, with the same conclusion for every separative condition-order code. No count of ambient external partitions is substituted. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {Θ : Obj.{u}}

def BooleanAt (V K Q Θ : Obj.{u}) :=
  ∀ (P B : Type (u+1)) [PartialOrder P] [CompleteBooleanAlgebra B]
    (e : Presentation P B) (k : P → Obj.{u}) (I : Type (u+1)) (v : I → Obj.{u})
    (C R g : Obj.{u}), C ∈ V → R ∈ V → OrderCode C R k → SetGeneric V C R g →
    Reflects e → DenseImages e → Enumeration K v → OldPartitionCount e k v V C K →
    RealSize (byNames V C g) omegaCode K → OrdinaryResult V C R g K Q Θ

def SeparatedAt (V K Q Θ : Obj.{u}) :=
  ∀ (C R g : Obj.{u}) [Separated C R], C ∈ V → R ∈ V → SetGeneric V C R g →
    PartitionCount V C R K → RealSize (byNames V C g) omegaCode K →
    OrdinaryResult V C R g K Q Θ

theorem general_boolean_17_9_4 (d : Ground V) (coll : Collection V)
    (s : SingularData V K M) (q : GroundPower V K Q) (cf : ∀ y ∈ M, ¬Cofinal V y K)
    (un : omegaCode ∈ M) (b : BethOmega V M Θ) :
    BooleanAt V K Q Θ ∧ SeparatedAt V K Q Θ := by
  constructor
  · intro P B _ _ e k I v C R g hc hr o gen ref den a count cont
    have l : Context V C R g e k := ⟨d,hc,hr,o,ref,gen⟩
    exact (l.producer coll den).ordinary_result s q un b
      (presented_faces_17_9_4 d coll hc hr o gen ref den a s q cf un b count cont)
  · intro C R g _ hc hr gen count cont
    exact (hereditary_domain_17_9_4 d coll hc hr gen).ordinary_result s q un b
      (ordinary_transfer_17_9_4 d coll hc hr gen s q cf un b count cont)

end IU1794.Extension.Internal.Ordinary.Total
end
