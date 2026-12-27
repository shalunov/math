import ExactCoordinates1794

/-! An ordinary universality number on the actual hereditary extension. The same labelled coordinates and incidences are used before and after forcing. -/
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
variable {Θ : Obj.{u}}

structure FaceConclusion (V C R g K Q Θ : Obj.{u}) : Prop where
  count : PartitionCount V C R K
  preserve : PreservedPower V C g K Q
  continuum : RealSize (byNames V C g) omegaCode K
  theta : Θ ∈ K
  old : Θ ∈ V
  present : Θ ∈ byNames V C g
  bound : SetAtMost (byNames V C g) Θ K
  strict : ¬SetAtMost (byNames V C g) K Θ
  arities : ∀ n : ℕ, 2 ≤ n →
    ∃ (I : Type (u+1)) (_ : Fintype I) (_ : Nontrivial I) (X : I → Type (u+1)) (c : Coordinates X),
      Fintype.card I = n ∧ c.nodes ∈ V ∧ c.ports ∈ V ∧ c.edges ∈ V ∧
      c.nodes ∈ byNames V C g ∧ c.ports ∈ byNames V C g ∧ c.edges ∈ byNames V C g ∧
      c.axesIn V Θ ∧ c.axesIn (byNames V C g) Θ ∧ ∃ t, c.Exact V (byNames V C g) K Q t

theorem Producer.face_result (p : Producer V C R g e k)
    (s : SingularData V K M) (q : GroundPower V K Q) (cf : ∀ y ∈ M, ¬Cofinal V y K)
    (un : omegaCode ∈ M) (b : BethOmega V M Θ)
    (count : PartitionCount V C R K) (cont : RealSize (byNames V C g) omegaCode K) :
    FaceConclusion V C R g K Q Θ := by
  have d := p.context.d
  have old := PSet.subset_iff.mp p.old
  have ho := s.ordinal.trans s.short un
  have t := b.bound d s (cf _ un)
  have ht := d.trans s.ground t
  have r := p.preserved_power s q count
  refine ⟨count,r,cont,t,ht,old ht,p.old_bound (d.inclusion ht s.ground
    (PSet.subset_iff.mpr fun _ h => s.ordinal.trans t h)),r.kappa _ t,fun n hn => ?_⟩
  obtain ⟨I,f,j,X,c,h,w,a⟩ := d.named_axes s cf ho b n hn
  exact ⟨I,f,j,X,c,h,w.nodes,w.ports,w.edges,old w.nodes,old w.ports,old w.edges,a,
    p.preserve_axes a,p.coded_exact s q cf count cont ho t w⟩

theorem ordinary_transfer_17_9_4 [Separated C R] (d : Ground V) (coll : Collection V)
    (hc : C ∈ V) (hr : R ∈ V) (h : SetGeneric V C R g)
    (s : SingularData V K M) (q : GroundPower V K Q) (cf : ∀ y ∈ M, ¬Cofinal V y K)
    (un : omegaCode ∈ M) (b : BethOmega V M Θ)
    (count : PartitionCount V C R K) (cont : RealSize (byNames V C g) omegaCode K) :
    FaceConclusion V C R g K Q Θ :=
  (hereditary_domain_17_9_4 d coll hc hr h).face_result s q cf un b count cont

end IU1794.Extension.Internal.Ordinary.Total
end
