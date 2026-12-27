import CountableSegments1794

/-! A short cofinal sequence would cover the first uncountable ordinal by a short product. The covering graph is a bounded relation in V. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

def EnumerateSegment (J M f A L z y : Obj.{u}) :=
  ∃ j ∈ J, ∃ n ∈ omegaCode, z.Equiv (pairSet j n) ∧
    ∃ i ∈ M, pairSet j i ∈ f ∧ y ∈ i ∧ ∃ F ∈ A, FirstSegment A L i F ∧ pairSet n y ∈ F

set_option maxHeartbeats 1200000 in
theorem Ground.first_uncountable (d : Ground V) (s : SingularData V K M) (q : GroundPower V K Q)
    (m : NextInitial V omegaCode M) (hj : J ∈ M) : ¬Cofinal V J M := by
  rintro ⟨f,hf,u,sur⟩
  have mv := d.trans s.ground s.short
  have ov := d.trans mv m.1
  have jv := d.trans mv hj
  obtain ⟨_,ht,pr⟩ := d.product ov s.ground
  obtain ⟨A,ha,a⟩ := d.power ht
  obtain ⟨L,hl,o⟩ := d.graph_order s q (s.ordinal.trans s.short m.1) ht pr ha a
  obtain ⟨Z,hz,r⟩ := d.product jv ov
  obtain ⟨_,hi,le⟩ := d.short_times ov (omega_initial V) (d.natural_square ov)
    (tick_in 0) (tick_in 1) (tick_ne _ _ (by omega)) mv (s.ordinal.element s.short)
    m.1 hj ov (d.self_le ov) hz r
  refine m.2.1 _ hi (d.compose mv hz (d.trans mv hi) ?_ le)
  apply d.map_bound hz mv (EnumerateSegment J M f A L)
  · unfold Binary EnumerateSegment FirstSegment Before SegmentMap SingleOn
    ground_formula
  · rintro _ _ _ _ ez ey ⟨_,h₁,_,h₂,e,_,h₃,l,i,_,h₄,m',t⟩
    exact ⟨_,h₁,_,h₂,ez.symm.trans e,_,h₃,l,(PSet.Mem.congr_left ey).mp i,
      _,h₄,m',(PSet.Mem.congr_left (pairSet_congr (.refl _) ey)).mp t⟩
  · rintro _ _ _ _ _ _ ⟨_,h₁,_,h₂,e,_,h₃,l,i,_,h₄,m',t⟩
      ⟨_,_,_,_,e',_,h₃',l',i',_,h₄',n',t'⟩
    obtain ⟨ej,en⟩ := groundPair_inj (e'.symm.trans e)
    have ei := (u.2 _ h₁).2 _ h₃' _ h₃
      ((PSet.Mem.congr_left (pairSet_congr ej (.refl _))).mp l') l
    have eg := FirstSegment.unique o h₄' h₄ n' m' ei
    exact m'.1.1 _ h₂ _ i _ ((PSet.Mem.congr_right ei).mp i') t
      ((PSet.Mem.congr_right eg).mp ((PSet.Mem.congr_left (pairSet_congr en (.refl _))).mp t'))
  · intro y hy
    obtain ⟨_,hj',_,hi',e,r'⟩ := sur y hy
    obtain ⟨_,hg,b⟩ := d.first_segment s m ht pr a o hi'
    obtain ⟨_,hn,w⟩ := b.1.2 _ r'
    exact ⟨_,(r _).mpr ⟨_,hj',_,hn,.refl _⟩,_,hj',_,hn,.refl _,_,hi',e,r',_,hg,b,w⟩

end IU1794.Extension.Internal.Ordinary.Total
end
