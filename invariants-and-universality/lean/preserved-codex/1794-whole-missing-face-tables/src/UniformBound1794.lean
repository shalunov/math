import ShortSupports1794

/-! Collect possible values into a single ground relation on J times M.
The union is formed by bounded ground separation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

def AllPossible (C J t y : Obj.{u}) := ∃ j ∈ J, ∃ p ∈ C, tag3 j y p ∈ t

variable {L A N : Obj.{u}}

def DecodeRow (C K J M L N H t z y : Obj.{u}) :=
  ∃ j ∈ J, ∃ i ∈ M, z.Equiv (pairSet j i) ∧
    ∃ Y ∈ N, PossibleRow C K t j Y ∧ y ∈ Y ∧ Ranks Y L M H y i

set_option maxHeartbeats 2400000 in
theorem Ground.uniform (d : Ground V) (hc : C ∈ V) (hk : K ∈ V)
    (hj : J ∈ V) (hm : M ∈ V) (om : OrdinalDomain M) (ht : t ∈ V)
    (pool : RankPool V K M T H) (hl : L ∈ V) (lin : Arrangement K L)
    (ha : A ∈ V) (cart : Cartesian J M A)
    (rows : ∀ x ∈ J, ∃ Y ∈ V, PossibleRow C K t x Y ∧
      ∃ i ∈ M, ∀ y ∈ Y, ∃ j ∈ i, Ranks Y L M H y j) :
    ∃ W ∈ V, (∀ y, y ∈ W ↔ y ∈ K ∧ AllPossible C J t y) ∧ SetAtMost V W A := by
  have fh : Formula V (AllPossible C J t) := by unfold AllPossible tag3; ground_formula
  obtain ⟨W,hw,w⟩ := d.sep hk _ fh
  obtain ⟨N,hn,p⟩ := d.power hk
  have hh := pool.codes
  refine ⟨_,hw,w,?_⟩
  apply d.map_bound ha hw (DecodeRow C K J M L N H t)
  · unfold Binary DecodeRow PossibleRow Ranks Matching Stage Before tag3
    simp only [iff_iff_implies_and_implies]
    ground_formula
  · rintro z y a b ez ey ⟨_,hj',_,hi,u,_,hy,s,b₁,v⟩
    exact ⟨_,hj',_,hi,ez.symm.trans u,_,hy,s,(PSet.Mem.congr_left ey).mp b₁,v.move (.refl _) ey (.refl _)⟩
  · rintro z _ x _ y _ ⟨j,_,i,hi,ez,Y,hy,s,xv,v⟩ ⟨j',_,i',_,ez',Z,_,s',yv,v'⟩
    obtain ⟨ej,ei⟩ := groundPair_inj (ez'.symm.trans ez)
    have s'' : PossibleRow C K t j Z := by
      simpa only [PossibleRow,tag3,PSet.Mem.congr_left (pairSet_congr
        (pairSet_congr ej (.refl _)) (.refl _))] using s'
    have e' := s''.ext s
    have sub : Y ⊆ K := PSet.subset_iff.mpr s.1
    obtain ⟨F,r⟩ := pool.maximal d hm (d.trans hn hy) sub hl
    have vv := v'.move e' (.refl y) ei
    exact r.matching.inverse (lin.restrict sub) om hi xv ((PSet.Mem.congr_right e').mp yv)
      ((r.rank _ _).mpr v) ((r.rank _ _).mpr vv)
  · intro y hy
    obtain ⟨yk,x,hx,q,hq,e'⟩ := (w _).mp hy
    obtain ⟨Y,yv,s,i,hi,h⟩ := rows _ hx
    have yy := (s.2 y yk).mpr ⟨_,hq,e'⟩
    obtain ⟨j,ji,v⟩ := h _ yy
    have jm := om.trans hi ji
    exact ⟨_,(cart _).mpr ⟨_,hx,_,jm,.refl _⟩,_,hx,_,jm,.refl _,
      _,(p _ yv).mpr (PSet.subset_iff.mpr s.1),s,yy,v⟩

end IU1794.Extension.Internal.Ordinary.Total
end
