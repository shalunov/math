import RealizedTables1794

/-! Missing face tables, Boundary-of-Universality.tex 5689–5719. The ordinary universe consists of the valuations of all hereditary names over the indicated ground order at the given filter. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

theorem missing_face_tables_ordinary_17_9_4 (d : Ground V) (coll : Collection V)
    (w : WellOrderable V) :
    (GroundGCH V → ∀ M K, NextInitial V omegaCode M → LimitAleph V M K →
      ∃ Θ Q, AlephOmega V M Θ ∧ NextInitial V K Q ∧ GroundPower V K Q ∧
        CohenAt V K (fun C R g =>
          Realized V C R g K Q Θ ∧ FixedConclusion V C R g M K Q Θ)) ∧
    (∀ K M, SingularData V K M → (∀ y ∈ M, ¬Cofinal V y K) → omegaCode ∈ M →
      ∃ Θ Q, BethOmega V M Θ ∧ Θ ∈ K ∧ GroundPower V K Q ∧
        (∀ (P B : Type (u+1)) [PartialOrder P] [CompleteBooleanAlgebra B]
          (e : Presentation P B) (k : P → Obj.{u}) (I : Type (u+1)) (v : I → Obj.{u})
          (C R g : Obj.{u}), C ∈ V → R ∈ V → OrderCode C R k → SetGeneric V C R g →
          Reflects e → DenseImages e → Enumeration K v → OldPartitionCount e k v V C K →
          RealSize (byNames V C g) omegaCode K → Realized V C R g K Q Θ) ∧
        (∀ (C R g : Obj.{u}) [Separated C R], C ∈ V → R ∈ V → SetGeneric V C R g →
          PartitionCount V C R K → RealSize (byNames V C g) omegaCode K →
          Realized V C R g K Q Θ) ∧
        CohenAt V K (fun C R g => Realized V C R g K Q Θ ∧ SetInitial (byNames V C g) Θ)) := by
  constructor
  · intro h M K m a
    have ho := a.ordinal.trans a.index m.1
    obtain ⟨Q,q⟩ := d.power_code w a.ground a.ordinal
    obtain ⟨Θ,b⟩ := d.beth_code w (a.data d h) ho
    have aleph := b.aleph d h m
    have next := d.gch_step h a.ground a.ordinal
      (PSet.subset_iff.mpr fun _ t => a.ordinal.trans ho t)
      a.initial q.ground q.ordinal ⟨q.initial,q.subsets⟩
    exact ⟨Θ,Q,aleph,next,q,(fixed_cohen_17_9_4 d coll h a aleph q.ground q.ordinal next).realize
      d coll a.ground ho q.ground⟩
  · intro K M s cf un
    have ho := s.ordinal.trans s.short un
    have ov := d.trans s.ground ho
    obtain ⟨Q,q⟩ := d.power_code w s.ground s.ordinal
    obtain ⟨Θ,b⟩ := d.beth_code w s ho
    obtain ⟨a,r⟩ := general_boolean_17_9_4 d coll s q cf un b
    refine ⟨Θ,Q,b,b.bound d s (cf _ un),q,?_,?_,
      (general_cohen_17_9_4 d coll s q cf un b).realize d coll s.ground ho q.ground⟩
    · intro P B _ _ e k I v C R g hc hr o gen ref den u count cont
      have l : Context V C R g e k := ⟨d,hc,hr,o,ref,gen⟩
      exact (l.producer coll den).realize ov q.ground
        (a P B e k I v C R g hc hr o gen ref den u count cont)
    · intro C R g _ hc hr gen count cont
      exact (hereditary_domain_17_9_4 d coll hc hr gen).realize ov q.ground
        (r C R g hc hr gen count cont)

end IU1794.Extension.Internal.Ordinary.Total
end
