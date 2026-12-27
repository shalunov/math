import SmallImages1794

/-! Uniform counting inside V of short subsets of the old power set, indexed by a product strictly below Q. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {A L N : Obj.{u}}

def SliceOf (A F t Y : Obj.{u}) :=
  (∀ y ∈ Y, y ∈ A) ∧ ∀ y ∈ A, y ∈ Y ↔ pairSet t y ∈ F

theorem SliceOf.ext (s : SliceOf A F t Y) (h : SliceOf A F r Z)
    (e : t.Equiv r) : Y.Equiv Z := by
  have u : SliceOf A F r Y := by
    simpa only [SliceOf,PSet.Mem.congr_left (pairSet_congr e (.refl _))] using s
  exact PSet.Mem.ext fun y =>
    ⟨fun a => (h.2 _ (u.1 _ a)).mpr ((u.2 _ (u.1 _ a)).mp a),
     fun a => (u.2 _ (h.1 _ a)).mpr ((h.2 _ (h.1 _ a)).mp a)⟩

def BySlice (A F T K L N H z y : Obj.{u}) :=
  ∃ t ∈ T, ∃ j ∈ K, z.Equiv (pairSet t j) ∧
    ∃ Y ∈ N, SliceOf A F t Y ∧ y ∈ Y ∧ Ranks Y L K H y j

set_option maxHeartbeats 1900000 in
theorem Ground.count_slices (d : Ground V) (s : SingularData V K M)
    (ha : A ∈ V) (hl : L ∈ V) (lin : Arrangement A L)
    (ht : T ∈ V) (hf : F ∈ V) (hb : b ∈ V) (cart : Cartesian T K b)
    (rows : ∀ t ∈ T, ∃ Y ∈ V, SliceOf A F t Y ∧ Short V K Y)
    (all : ∀ y ∈ A, ∃ t ∈ T, pairSet t y ∈ F) : SetAtMost V A b := by
  have hk := s.ground
  obtain ⟨_,H,pool⟩ := d.rank_pool ha hk
  have hh := pool.codes
  obtain ⟨N,hn,p⟩ := d.power ha
  apply d.map_bound hb ha (BySlice A F T K L N H)
  · unfold Binary BySlice SliceOf Ranks Matching Stage Before
    simp only [iff_iff_implies_and_implies]
    ground_formula
  · rintro w x a b ew ex ⟨_,hi,_,hj,eq,_,hy,r,xm,v⟩
    exact ⟨_,hi,_,hj,ew.symm.trans eq,_,hy,r,(PSet.Mem.congr_left ex).mp xm,
      v.move (.refl _) ex (.refl _)⟩
  · rintro w _ x _ y _ ⟨i,_,j,hj,ez,Y,hy,r,xm,v⟩ ⟨_,_,_,_,ez',_,_,r',ym,v'⟩
    obtain ⟨ei,ej⟩ := groundPair_inj (ez'.symm.trans ez)
    have e := r'.ext r ei
    have sub : Y ⊆ A := PSet.subset_iff.mpr r.1
    obtain ⟨_,m⟩ := pool.maximal d hk (d.trans hn hy) sub hl
    exact m.matching.inverse (lin.restrict sub) s.ordinal hj xm ((PSet.Mem.congr_right e).mp ym)
      ((m.rank _ _).mpr v) ((m.rank _ _).mpr (v'.move e (.refl _) ej))
  · intro z h
    obtain ⟨_,hi,e'⟩ := all _ h
    obtain ⟨Y,hy,r,sm⟩ := rows _ hi
    have sub : Y ⊆ A := PSet.subset_iff.mpr r.1
    obtain ⟨_,m⟩ := pool.maximal d hk hy sub hl
    have yz := (r.2 _ h).mpr e'
    obtain ⟨_,hk',t⟩ := m.shrink (lin.restrict sub) s.ordinal (sm.not_cover d hk s.initial hy)
    obtain ⟨_,hj,v⟩ := t _ yz
    have jk := s.ordinal.trans hk' hj
    exact ⟨_,(cart _).mpr ⟨_,hi,_,jk,.refl _⟩,_,hi,_,jk,.refl _,
      _,(p _ hy).mpr sub,r,yz,v⟩

end IU1794.Extension.Internal.Ordinary.Total
end
