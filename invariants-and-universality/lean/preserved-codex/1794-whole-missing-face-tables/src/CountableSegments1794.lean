import LimitAlephData1794

/-! Each proper segment of the first uncountable ordinal has a countable enumeration. Choose the first such partial enumeration in an old well-order of the coded graphs. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {L A : Obj.{u}}

def SegmentMap (i F : Obj.{u}) :=
  SingleOn omegaCode i F ∧ ∀ y ∈ i, ∃ n ∈ omegaCode, pairSet n y ∈ F

def FirstSegment (A L i F : Obj.{u}) :=
  SegmentMap i F ∧ ∀ G ∈ A, Before L G F → ¬SegmentMap i G

theorem FirstSegment.unique (o : Arrangement A L) (hf : F ∈ A) (hh : H ∈ A)
    (r : FirstSegment A L i F) (t : FirstSegment A L j H) (eq : i.Equiv j) : F.Equiv H := by
  have v : FirstSegment A L i H := by
    simpa only [FirstSegment,SegmentMap,SingleOn,PSet.Mem.congr_right eq] using t
  rcases o.linear _ hf _ hh with u|u|u
  · exact (v.2 _ hf u r.1).elim
  · exact u
  · exact (r.2 _ hh u v.1).elim

theorem Ground.first_segment (d : Ground V) (s : SingularData V K M)
    (m : NextInitial V omegaCode M) (ht : T ∈ V) (cart : Cartesian omegaCode K T)
    (a : FullSubsets V T A) (o : Arrangement A L) (hi : i ∈ M) :
    ∃ F ∈ A, FirstSegment A L i F := by
  obtain ⟨_,hf,u,sur⟩ := m.at_most d (d.trans s.ground s.short) (s.ordinal.element s.short) hi
  have fm : Formula V (fun z => z ∈ T) := by ground_formula
  obtain ⟨G,hg,v⟩ := d.sep hf _ fm
  have sub : G ⊆ T := PSet.subset_iff.mpr fun _ h => ((v _).mp h).2
  have all : ∃ F ∈ A, SegmentMap i F := by
    refine ⟨_,(a _ hg).mpr sub,fun _ hx _ hy _ hz b c => u _ hx _ hy _ hz
      ((v _).mp b).1 ((v _).mp c).1,fun _ hy => ?_⟩
    obtain ⟨_,hn,t⟩ := sur _ hy
    exact ⟨_,hn,(v _).mpr ⟨t,(cart _).mpr ⟨_,hn,_,s.ordinal.trans s.short
      ((s.ordinal.element s.short).trans hi hy),.refl _⟩⟩⟩
  exact o.least _ all

end IU1794.Extension.Internal.Ordinary.Total
end
