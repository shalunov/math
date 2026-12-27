import BoundedGraphs1794

/-! Collect bounded graphs using the ranks in each bounded rectangle, all inside V. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {A O L N : Obj.{u}}

def Rectangle (A O i Y : Obj.{u}) :=
  (∀ z ∈ Y, z ∈ A) ∧ ∀ z ∈ A, z ∈ Y ↔ Box O i z

def IndexedBox (O A K L N H w z : Obj.{u}) :=
  ∃ i ∈ K, ∃ j ∈ K, w.Equiv (pairSet i j) ∧
    ∃ Y ∈ N, Rectangle A O i Y ∧ z ∈ Y ∧ Ranks Y L K H z j

theorem Rectangle.ext (h : Rectangle A O i Y) (h' : Rectangle A O j Z) (e : i.Equiv j) :
    Y.Equiv Z := by
  have t : Rectangle A O j Y := by simpa only [Rectangle,Box,PSet.Mem.congr_right e] using h
  exact PSet.Mem.ext fun z =>
    ⟨fun a => (h'.2 _ (t.1 _ a)).mpr ((t.2 _ (t.1 _ a)).mp a),
     fun a => (t.2 _ (h'.1 _ a)).mpr ((h'.2 _ (h'.1 _ a)).mp a)⟩

set_option maxHeartbeats 2600000 in
theorem Ground.bounded_graphs (d : Ground V) (s : SingularData V K M)
    (ho : O ∈ K) (ha : A ∈ V) (hl : L ∈ V) (lin : Arrangement A L) :
    ∃ Z ∈ V, (∀ z, z ∈ Z ↔ z ∈ A ∧ ∃ i ∈ K, Box O i z) ∧ SetAtMost V Z K := by
  have hk := s.ground
  have ov := d.trans hk ho
  obtain ⟨_,hw,cart,le⟩ := s.square d
  obtain ⟨_,H,pool⟩ := d.rank_pool ha hk
  have hh := pool.codes
  obtain ⟨N,hn,p⟩ := d.power ha
  have fm : Formula V (fun z => ∃ i ∈ K, Box O i z) := by unfold Box; ground_formula
  obtain ⟨Z,hz,u⟩ := d.sep ha _ fm
  refine ⟨_,hz,u,d.compose hz hw hk ?_ le⟩
  apply d.map_bound hw hz (IndexedBox O A K L N H)
  · unfold Binary IndexedBox Rectangle Box Ranks Matching Stage Before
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
    obtain ⟨za,i,hi,bx⟩ := (u _).mp h
    have iv := d.trans hk hi
    have form : Formula V (Box O i) := by unfold Box; ground_formula
    obtain ⟨Y,hy,b⟩ := d.sep ha _ form
    have sub : Y ⊆ A := PSet.subset_iff.mpr fun _ t => ((b _).mp t).1
    have r : Rectangle A O i Y :=
      ⟨fun _ t => PSet.subset_iff.mp sub t,fun _ t => (b _).trans (and_iff_right t)⟩
    obtain ⟨_,m⟩ := pool.maximal d hk hy sub hl
    have yz := (b _).mpr ⟨za,bx⟩
    obtain ⟨_,hk',t⟩ := m.shrink (lin.restrict sub) s.ordinal
      (d.box_small s ho hi hy (fun _ h => ((b _).mp h).2))
    obtain ⟨_,hj,v⟩ := t _ yz
    have jk := s.ordinal.trans hk' hj
    exact ⟨_,(cart _).mpr ⟨_,hi,_,jk,.refl _⟩,_,hi,_,jk,.refl _,
      _,(p _ hy).mpr sub,r,yz,v⟩

theorem Ground.count_sequences (d : Ground V) (s : SingularData V K M)
    (q : GroundPower V K Q) (ho : O ∈ K) (co : ¬Cofinal V O K) :
    ∃ Z ∈ V, SetAtMost V Z K ∧ ∀ z ∈ V, SetFunction O K z → z ∈ Z := by
  obtain ⟨_,ht,c⟩ := d.product (d.trans s.ground ho) s.ground
  obtain ⟨A,ha,p⟩ := d.power ht
  obtain ⟨_,hl,l⟩ := d.graph_order s q ho ht c ha p
  obtain ⟨Z,hz,b,m⟩ := d.bounded_graphs s ho ha hl l
  refine ⟨_,hz,m,fun z h f => (b _).mpr ⟨(p _ h).mpr ?_,s.bounded co h f⟩⟩
  exact PSet.subset_iff.mpr fun _ hw => (c _).mpr (f.1 _ hw)

end IU1794.Extension.Internal.Ordinary.Total
end
