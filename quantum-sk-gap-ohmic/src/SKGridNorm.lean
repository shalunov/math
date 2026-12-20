module
public import SKGridEvent

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

def cellIndex (β : ℝ) (m : ℕ) (t : ℝ) : Cell m :=
  if h : t ∈ Icc 0 β then (box_cover β m h).choose else ⟨0,by positivity⟩

def interpolate (β : ℝ) (m : ℕ) (p : History n) (t v : ℝ) :=
  bilinear β (cellIndex β m t) (cellIndex β m v) p t v

def gridValues (β : ℝ) (m : ℕ) (p : History n) :=
  {y : ℝ | ∃ t ∈ Icc 0 β, ∃ v ∈ Icc 0 β, y = |Q p t v - interpolate β m p t v|}

def gridNorm (β : ℝ) (m : ℕ) (p : History n) := sSup (gridValues β m p)

variable {β t v : ℝ} {m : ℕ}

theorem index_spec (m : ℕ) (ht : t ∈ Icc 0 β) : t ∈ box β (cellIndex β m t) := by
  rw [cellIndex,dif_pos ht];exact (box_cover β m ht).choose_spec

theorem cell_inside (hb : 0 < β) {i : Cell m} (ht : t ∈ box β i) : t ∈ Icc 0 β :=
  ⟨(endpoints hb i).1.trans ht.1,ht.2.trans (endpoints hb i).2.2⟩

theorem interpolate_eq (hb : 0 < β) (p : History n) {i j : Cell m}
    (ht : t ∈ box β i) (hv : v ∈ box β j) :
    interpolate β m p t v = bilinear β i j p t v :=
  bilinear_match hb (index_spec m (cell_inside hb ht)) (index_spec m (cell_inside hb hv)) ht hv p

theorem norm_event (hb : 0 < β) (hn : 0 < n) (m : ℕ) (ε : ℝ) :
    {p : History n | ε < gridNorm β m p} = badGrid β ε n m := by
  ext p
  have ne : (gridValues β m p).Nonempty :=
    ⟨_,0,⟨le_rfl,hb.le⟩,0,⟨le_rfl,hb.le⟩,rfl⟩
  have bu : BddAbove (gridValues β m p) := by
    refine ⟨2,?_⟩
    rintro y ⟨t,ht,v,hv,rfl⟩
    exact (abs_sub _ _).trans ((add_le_add (overlap_le hn _ _)
      (bilinear_bound hn hb (index_spec m ht) (index_spec m hv) p)).trans_eq (by norm_num))
  rw [Set.mem_ofPred,gridNorm,lt_csSup_iff bu ne]
  simp only [badGrid,Set.mem_iUnion,badSquare,Set.mem_ofPred_eq,missCell]
  constructor
  · rintro ⟨_,⟨t,ht,v,hv,rfl⟩,e⟩
    exact ⟨_,_,t,index_spec m ht,v,index_spec m hv,e⟩
  · rintro ⟨i,j,t,ht,v,hv,e⟩
    refine ⟨_,⟨t,cell_inside hb ht,v,cell_inside hb hv,rfl⟩,?_⟩
    rwa [interpolate_eq hb p ht hv]

theorem measurable_norm (hb : 0 < β) (hn : 0 < n) (m : ℕ) :
    Measurable (gridNorm (n := n) β m) := by
  apply measurable_of_Ioi
  intro ε
  change MeasurableSet {p : History n | ε < gridNorm β m p}
  rw [norm_event hb hn]
  exact bad_grid_meas β ε n m

-- REPORTS
end SK
end
end
#check SK.index_spec
#print axioms SK.index_spec
#check SK.cell_inside
#print axioms SK.cell_inside
#check SK.interpolate_eq
#print axioms SK.interpolate_eq
#check SK.norm_event
#print axioms SK.norm_event
#check SK.measurable_norm
#print axioms SK.measurable_norm
